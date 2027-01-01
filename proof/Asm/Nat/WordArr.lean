/-!
# Arrays of machine words as numbers, and the block step of SHA-256

An array of `n` words of 64 bits is the number `packW ws = w₀ + 2^64 w₁ + … + 2^(64 n)`: the words, and a top limb 1.

The definitions are those of `PureVeir/Semantics/WordArr.lean`. This package does not depend on the emitter's, so they
stand here a second time; `e2e/E2E/WordArrAgree.lean` proves that the two agree.

The primitive `Prim.sha256Absorb` is in `ShaNat.lean`: its definition uses operations on `Nat` only, and `absorbL` is its meaning.
-/

namespace AsmNat.WordArr

/-- The number of the words `ws`, with the top limb 1. -/
def packW : List UInt64 → Nat
  | [] => 1
  | w :: ws => w.toNat + 2 ^ 64 * packW ws

/-- The limb `i` of a number. -/
def limbW (x i : Nat) : UInt64 := UInt64.ofNat (x >>> (64 * i))

/-- The low `n` limbs of a number. -/
def unpackW (n x : Nat) : Vector UInt64 n := Vector.ofFn fun i => limbW x i.val

/-- The number `x` is an array of `n` words with bits of `mask` only. -/
def arrOk (n : Nat) (mask : UInt64) (x : Nat) : Bool :=
  (x >>> (64 * n) == 1) && (List.range n).all fun i => limbW x i &&& ~~~mask == 0

/-! ## The block step of SHA-256 -/

/-- The constants of the rounds. -/
def K : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The state of the rounds. -/
structure St where
  (a b c d e f g h : UInt32)

/-- One round, with the word `w` of the schedule and the constant `k`. -/
def round (s : St) (k w : UInt32) : St :=
  let t1 := s.h + (rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25) + ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + k + w
  let t2 := (rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22) + ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The next word of the schedule from the last 16. -/
def next (w : List UInt32) : UInt32 :=
  let x := w.getD 1 0
  let y := w.getD 14 0
  w.getD 0 0 + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w.getD 9 0 + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))

/-- The rounds with the constants `ks`; `w` are the next 16 words of the schedule. -/
def rounds : List UInt32 → List UInt32 → St → St
  | [], _, s => s
  | k :: ks, w, s => rounds ks (w.drop 1 ++ [next w]) (round s k (w.getD 0 0))

/-- The block step, on words of 32 bits. -/
def step (h w : List UInt32) : Vector UInt32 8 :=
  let g := fun i => h.getD i 0
  let s := rounds K w ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
  #v[g 0 + s.a, g 1 + s.b, g 2 + s.c, g 3 + s.d, g 4 + s.e, g 5 + s.f, g 6 + s.g, g 7 + s.h]

/-- The block step on words of 64 bits of which the upper half is zero. -/
def absorb (xs : List (List UInt64)) : Vector UInt64 8 :=
  (step ((xs.getD 0 []).map (·.toUInt32)) ((xs.getD 1 []).map (·.toUInt32))).map (·.toUInt64)

/-- The lengths of the arguments, and the bits that their words may have. -/
def shaArgs : List (Nat × UInt64) := [(8, 0xffffffff), (16, 0xffffffff)]

/-- The block step on a list of numbers. -/
def absorbL (xs : List Nat) : Nat :=
  if (shaArgs.zip xs).all fun p => arrOk p.1.1 p.1.2 p.2 then
    packW (absorb ((shaArgs.zip xs).map fun p => (unpackW p.1.1 p.2).toList)).toList
  else 0

end AsmNat.WordArr
