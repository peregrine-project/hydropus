import Asm.Nat.WordArr

/-!
# The block step of SHA-256 by operations on `Nat` only

`ShaN.absorb` is `WordArr.absorbL` on two numbers (`absorb_eq`), written as a chain of small definitions: each body is built from arguments, small
literals, operations of the kernel table and earlier definitions of the chain. So the equation of the primitive in the typed environment of a
program can be checked definition by definition (`Middle/ComposeK/PrimP1/Chain.lean`), with the earlier ones opaque.

* A state of the rounds is one number: 24 words of 64 bits, the 8 words of the state and the next 16 words of the schedule.
* An argument is an array of `n` words of 32 bits exactly if it equals the array of its own low halves (`nrm8`, `nrm16`); else the result is 0.
* The literals are raw and at most 64, since a literal of the typed environment is unary; a constant of a round is written by its digits.
-/

namespace AsmNat.ShaN

/-- One more hexadecimal digit. -/
def hx (a b : Nat) : Nat := Nat.add (Nat.mul a (nat_lit 16)) b
/-- The low 32 bits. -/
def lo (x : Nat) : Nat := Nat.mod x (Nat.pow (nat_lit 2) (nat_lit 32))
/-- The low half of the word `i`. -/
def get (x i : Nat) : Nat := lo (Nat.shiftRight x (Nat.mul (nat_lit 64) i))
/-- The word `v` below the words `r`. -/
def cat (v r : Nat) : Nat := Nat.add v (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 64)) r)
/-- Rotation to the right by `n` bits, for a word of 32 bits. The two parts have no common bit, so their sum is their disjunction. -/
def rot (x n : Nat) : Nat := lo (Nat.add (Nat.shiftRight x n) (Nat.shiftLeft x (Nat.sub (nat_lit 32) n)))
/-! `xₙ a b` and `aₙ a b` are the exclusive or and the conjunction of the low `n` bits. They do not use `Nat.xor` and `Nat.land`: these are
defined by well-founded recursion, and the generator of the typed environment refuses the type `Acc`. -/
def x1 (a b : Nat) : Nat := Nat.mod (Nat.add a b) (nat_lit 2)
def x2 (a b : Nat) : Nat :=
  Nat.add (x1 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 1)) (x1 (Nat.shiftRight a (nat_lit 1)) (Nat.shiftRight b (nat_lit 1))))
def x4 (a b : Nat) : Nat :=
  Nat.add (x2 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 2)) (x2 (Nat.shiftRight a (nat_lit 2)) (Nat.shiftRight b (nat_lit 2))))
def x8 (a b : Nat) : Nat :=
  Nat.add (x4 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 4)) (x4 (Nat.shiftRight a (nat_lit 4)) (Nat.shiftRight b (nat_lit 4))))
def x16 (a b : Nat) : Nat :=
  Nat.add (x8 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 8)) (x8 (Nat.shiftRight a (nat_lit 8)) (Nat.shiftRight b (nat_lit 8))))
def x32 (a b : Nat) : Nat :=
  Nat.add (x16 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 16)) (x16 (Nat.shiftRight a (nat_lit 16)) (Nat.shiftRight b (nat_lit 16))))
def a1 (a b : Nat) : Nat := Nat.mul (Nat.mod a (nat_lit 2)) (Nat.mod b (nat_lit 2))
def a2 (a b : Nat) : Nat :=
  Nat.add (a1 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 1)) (a1 (Nat.shiftRight a (nat_lit 1)) (Nat.shiftRight b (nat_lit 1))))
def a4 (a b : Nat) : Nat :=
  Nat.add (a2 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 2)) (a2 (Nat.shiftRight a (nat_lit 2)) (Nat.shiftRight b (nat_lit 2))))
def a8 (a b : Nat) : Nat :=
  Nat.add (a4 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 4)) (a4 (Nat.shiftRight a (nat_lit 4)) (Nat.shiftRight b (nat_lit 4))))
def a16 (a b : Nat) : Nat :=
  Nat.add (a8 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 8)) (a8 (Nat.shiftRight a (nat_lit 8)) (Nat.shiftRight b (nat_lit 8))))
def a32 (a b : Nat) : Nat :=
  Nat.add (a16 a b) (Nat.mul (Nat.pow (nat_lit 2) (nat_lit 16)) (a16 (Nat.shiftRight a (nat_lit 16)) (Nat.shiftRight b (nat_lit 16))))
def bs0 (a : Nat) : Nat := x32 (x32 (rot a (nat_lit 2)) (rot a (nat_lit 13))) (rot a (nat_lit 22))
def bs1 (e : Nat) : Nat := x32 (x32 (rot e (nat_lit 6)) (rot e (nat_lit 11))) (rot e (nat_lit 25))
def ss0 (x : Nat) : Nat := x32 (x32 (rot x (nat_lit 7)) (rot x (nat_lit 18))) (Nat.shiftRight x (nat_lit 3))
def ss1 (y : Nat) : Nat := x32 (x32 (rot y (nat_lit 17)) (rot y (nat_lit 19))) (Nat.shiftRight y (nat_lit 10))
def ch (x : Nat) : Nat :=
  x32 (a32 (get x (nat_lit 4)) (get x (nat_lit 5)))
    (a32 (Nat.sub (Nat.sub (Nat.pow (nat_lit 2) (nat_lit 32)) (nat_lit 1)) (get x (nat_lit 4))) (get x (nat_lit 6)))
def maj (x : Nat) : Nat :=
  x32 (x32 (a32 (get x (nat_lit 0)) (get x (nat_lit 1))) (a32 (get x (nat_lit 0)) (get x (nat_lit 2))))
    (a32 (get x (nat_lit 1)) (get x (nat_lit 2)))
def t1 (x k : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (get x (nat_lit 7)) (bs1 (get x (nat_lit 4)))) (ch x)) k) (get x (nat_lit 8))
def t2 (x : Nat) : Nat := Nat.add (bs0 (get x (nat_lit 0))) (maj x)
/-- The next word of the schedule. -/
def wnext (x : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (get x (nat_lit 8)) (ss0 (get x (nat_lit 9)))) (get x (nat_lit 17))) (ss1 (get x (nat_lit 22)))
/-- One round on the 8 words of the state and the next 16 words of the schedule. -/
def round (x k : Nat) : Nat :=
  cat (lo (Nat.add (t1 x k) (t2 x))) (cat (get x (nat_lit 0)) (cat (get x (nat_lit 1)) (cat (get x (nat_lit 2))
    (cat (lo (Nat.add (get x (nat_lit 3)) (t1 x k))) (cat (get x (nat_lit 4)) (cat (get x (nat_lit 5)) (cat (get x (nat_lit 6))
      (cat (get x (nat_lit 9)) (cat (get x (nat_lit 10)) (cat (get x (nat_lit 11)) (cat (get x (nat_lit 12))
        (cat (get x (nat_lit 13)) (cat (get x (nat_lit 14)) (cat (get x (nat_lit 15)) (cat (get x (nat_lit 16))
          (cat (get x (nat_lit 17)) (cat (get x (nat_lit 18)) (cat (get x (nat_lit 19)) (cat (get x (nat_lit 20))
            (cat (get x (nat_lit 21)) (cat (get x (nat_lit 22)) (cat (get x (nat_lit 23)) (cat (lo (wnext x)) (nat_lit 0))))))))))))))))))))))))

open Lean in
/-- A number of 32 bits by its 8 hexadecimal digits. -/
macro "k% " n:num : term => do
  let v := n.getNat
  let mut t ← `(term| (nat_lit $(quote (v / 16 ^ 7 % 16))))
  for i in [1:8] do t ← `(term| (hx $t (nat_lit $(quote (v / 16 ^ (7 - i) % 16)))))
  return t

def rs0 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0x428a2f98)) (k% 0x71374491)) (k% 0xb5c0fbcf)) (k% 0xe9b5dba5)) (k% 0x3956c25b)) (k% 0x59f111f1)) (k% 0x923f82a4)) (k% 0xab1c5ed5)
def rs1 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0xd807aa98)) (k% 0x12835b01)) (k% 0x243185be)) (k% 0x550c7dc3)) (k% 0x72be5d74)) (k% 0x80deb1fe)) (k% 0x9bdc06a7)) (k% 0xc19bf174)
def rs2 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0xe49b69c1)) (k% 0xefbe4786)) (k% 0x0fc19dc6)) (k% 0x240ca1cc)) (k% 0x2de92c6f)) (k% 0x4a7484aa)) (k% 0x5cb0a9dc)) (k% 0x76f988da)
def rs3 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0x983e5152)) (k% 0xa831c66d)) (k% 0xb00327c8)) (k% 0xbf597fc7)) (k% 0xc6e00bf3)) (k% 0xd5a79147)) (k% 0x06ca6351)) (k% 0x14292967)
def rs4 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0x27b70a85)) (k% 0x2e1b2138)) (k% 0x4d2c6dfc)) (k% 0x53380d13)) (k% 0x650a7354)) (k% 0x766a0abb)) (k% 0x81c2c92e)) (k% 0x92722c85)
def rs5 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0xa2bfe8a1)) (k% 0xa81a664b)) (k% 0xc24b8b70)) (k% 0xc76c51a3)) (k% 0xd192e819)) (k% 0xd6990624)) (k% 0xf40e3585)) (k% 0x106aa070)
def rs6 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0x19a4c116)) (k% 0x1e376c08)) (k% 0x2748774c)) (k% 0x34b0bcb5)) (k% 0x391c0cb3)) (k% 0x4ed8aa4a)) (k% 0x5b9cca4f)) (k% 0x682e6ff3)
def rs7 (x : Nat) : Nat := round (round (round (round (round (round (round (round x
  (k% 0x748f82ee)) (k% 0x78a5636f)) (k% 0x84c87814)) (k% 0x8cc70208)) (k% 0x90befffa)) (k% 0xa4506ceb)) (k% 0xbef9a3f7)) (k% 0xc67178f2)
/-- The state and the block, as one number. -/
def start (h w : Nat) : Nat :=
  cat (get h (nat_lit 0)) (cat (get h (nat_lit 1)) (cat (get h (nat_lit 2)) (cat (get h (nat_lit 3))
    (cat (get h (nat_lit 4)) (cat (get h (nat_lit 5)) (cat (get h (nat_lit 6)) (cat (get h (nat_lit 7))
      (cat (get w (nat_lit 0)) (cat (get w (nat_lit 1)) (cat (get w (nat_lit 2)) (cat (get w (nat_lit 3))
        (cat (get w (nat_lit 4)) (cat (get w (nat_lit 5)) (cat (get w (nat_lit 6)) (cat (get w (nat_lit 7))
          (cat (get w (nat_lit 8)) (cat (get w (nat_lit 9)) (cat (get w (nat_lit 10)) (cat (get w (nat_lit 11))
            (cat (get w (nat_lit 12)) (cat (get w (nat_lit 13)) (cat (get w (nat_lit 14)) (cat (get w (nat_lit 15))
              (nat_lit 0))))))))))))))))))))))))
/-- The sum of the old state and the new one, as an array. -/
def fin (h x : Nat) : Nat :=
  cat (lo (Nat.add (get h (nat_lit 0)) (get x (nat_lit 0)))) (cat (lo (Nat.add (get h (nat_lit 1)) (get x (nat_lit 1))))
    (cat (lo (Nat.add (get h (nat_lit 2)) (get x (nat_lit 2)))) (cat (lo (Nat.add (get h (nat_lit 3)) (get x (nat_lit 3))))
      (cat (lo (Nat.add (get h (nat_lit 4)) (get x (nat_lit 4)))) (cat (lo (Nat.add (get h (nat_lit 5)) (get x (nat_lit 5))))
        (cat (lo (Nat.add (get h (nat_lit 6)) (get x (nat_lit 6)))) (cat (lo (Nat.add (get h (nat_lit 7)) (get x (nat_lit 7))))
          (nat_lit 1))))))))
/-- The array of the low halves of the first 8 words: `x` itself exactly if it is an array of 8 words of 32 bits. -/
def nrm8 (x : Nat) : Nat :=
  cat (get x (nat_lit 0)) (cat (get x (nat_lit 1)) (cat (get x (nat_lit 2)) (cat (get x (nat_lit 3))
    (cat (get x (nat_lit 4)) (cat (get x (nat_lit 5)) (cat (get x (nat_lit 6)) (cat (get x (nat_lit 7)) (nat_lit 1))))))))
def nrm16 (x : Nat) : Nat :=
  cat (get x (nat_lit 0)) (cat (get x (nat_lit 1)) (cat (get x (nat_lit 2)) (cat (get x (nat_lit 3))
    (cat (get x (nat_lit 4)) (cat (get x (nat_lit 5)) (cat (get x (nat_lit 6)) (cat (get x (nat_lit 7))
      (cat (get x (nat_lit 8)) (cat (get x (nat_lit 9)) (cat (get x (nat_lit 10)) (cat (get x (nat_lit 11))
        (cat (get x (nat_lit 12)) (cat (get x (nat_lit 13)) (cat (get x (nat_lit 14)) (cat (get x (nat_lit 15)) (nat_lit 1))))))))))))))))
/-- 0 exactly if the numbers are equal. -/
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- **The block step.** -/
def absorb (h w : Nat) : Nat :=
  Nat.mul (Nat.sub (nat_lit 1) (Nat.add (dist h (nrm8 h)) (dist w (nrm16 w))))
    (fin h (rs7 (rs6 (rs5 (rs4 (rs3 (rs2 (rs1 (rs0 (start h w))))))))))

/-! ## The words of a packed number -/

open WordArr (St rotr next)

def pack : List Nat → Nat
  | [] => 0
  | v :: r => cat v (pack r)

theorem lo_eq (x : Nat) : lo x = x % 2 ^ 32 := rfl

theorem get_cat_zero (v r : Nat) : get (cat v r) 0 = lo v := by
  show ((v + 2 ^ 64 * r) >>> (64 * 0)) % 2 ^ 32 = v % 2 ^ 32
  simp only [Nat.mul_zero, Nat.shiftRight_zero]; omega

theorem get_cat_succ {v r i : Nat} (h : v < 2 ^ 64) : get (cat v r) (i + 1) = get r i := by
  show ((v + 2 ^ 64 * r) >>> (64 * (i + 1))) % 2 ^ 32 = (r >>> (64 * i)) % 2 ^ 32
  rw [Nat.mul_add, Nat.add_comm (64 * i), Nat.mul_one, Nat.shiftRight_add]
  congr 2
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem get_pack : ∀ (L : List UInt32) (i : Nat), get (pack (L.map (·.toNat))) i = (L.getD i 0).toNat
  | [], i => by
    show (0 >>> (64 * i)) % 2 ^ 32 = 0
    simp
  | v :: r, 0 => by
    rw [List.map_cons, pack, get_cat_zero, lo_eq]; exact Nat.mod_eq_of_lt v.toNat_lt
  | v :: r, i + 1 => by
    rw [List.map_cons, pack, get_cat_succ (Nat.lt_of_lt_of_le v.toNat_lt (by decide)), get_pack r i]; rfl

/-! ## The functions of a round -/

theorem rot_spec (x n : UInt32) (h0 : 0 < n.toNat) (h1 : n.toNat < 32) : rot x.toNat n.toNat = (rotr x n).toNat := by
  have hx := x.toNat_lt
  have hs : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub]
    show (2 ^ 32 - n.toNat + 32) % 2 ^ 32 = _
    omega
  show (x.toNat >>> n.toNat + x.toNat <<< (32 - n.toNat)) % 2 ^ 32 = _
  have hb : x.toNat >>> n.toNat < 2 ^ (32 - n.toNat) := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add, show n.toNat + (32 - n.toNat) = 32 by omega]; exact hx
  have hor : x.toNat >>> n.toNat + x.toNat <<< (32 - n.toNat) = x.toNat >>> n.toNat ||| x.toNat <<< (32 - n.toNat) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hb, Nat.or_comm]
  rw [hor, rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, hs, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (show 32 - n.toNat < 32 by omega), Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx)]

/-- The low `2 n` bits of a number from the low `n` bits of its two halves. -/
theorem mod_double (x n : Nat) : x % 2 ^ n + 2 ^ n * ((x >>> n) % 2 ^ n) = x % 2 ^ (n + n) := by
  rw [Nat.pow_add, Nat.mod_mul, Nat.shiftRight_eq_div_pow]

theorem xor_double {f : Nat → Nat → Nat} {n : Nat} (hf : ∀ a b, f a b = (a ^^^ b) % 2 ^ n) (a b : Nat) :
    Nat.add (f a b) (Nat.mul (Nat.pow 2 n) (f (Nat.shiftRight a n) (Nat.shiftRight b n))) = (a ^^^ b) % 2 ^ (n + n) := by
  rw [hf, hf, ← mod_double, Nat.shiftRight_xor_distrib]; rfl

theorem and_double {f : Nat → Nat → Nat} {n : Nat} (hf : ∀ a b, f a b = (a &&& b) % 2 ^ n) (a b : Nat) :
    Nat.add (f a b) (Nat.mul (Nat.pow 2 n) (f (Nat.shiftRight a n) (Nat.shiftRight b n))) = (a &&& b) % 2 ^ (n + n) := by
  rw [hf, hf, ← mod_double, Nat.shiftRight_and_distrib]; rfl

theorem x1_eq (a b : Nat) : x1 a b = (a ^^^ b) % 2 ^ 1 := by
  show (a + b) % 2 = _
  rw [Nat.xor_mod_two_pow, Nat.pow_one, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] <;> rfl
theorem a1_eq (a b : Nat) : a1 a b = (a &&& b) % 2 ^ 1 := by
  show (a % 2) * (b % 2) = _
  rw [Nat.and_mod_two_pow]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;>
    simp only [Nat.pow_one, h, h'] <;> rfl
theorem x2_eq (a b : Nat) : x2 a b = (a ^^^ b) % 2 ^ 2 := xor_double x1_eq a b
theorem x4_eq (a b : Nat) : x4 a b = (a ^^^ b) % 2 ^ 4 := xor_double x2_eq a b
theorem x8_eq (a b : Nat) : x8 a b = (a ^^^ b) % 2 ^ 8 := xor_double x4_eq a b
theorem x16_eq (a b : Nat) : x16 a b = (a ^^^ b) % 2 ^ 16 := xor_double x8_eq a b
theorem x32_eq (a b : Nat) : x32 a b = (a ^^^ b) % 2 ^ 32 := xor_double x16_eq a b
theorem a2_eq (a b : Nat) : a2 a b = (a &&& b) % 2 ^ 2 := and_double a1_eq a b
theorem a4_eq (a b : Nat) : a4 a b = (a &&& b) % 2 ^ 4 := and_double a2_eq a b
theorem a8_eq (a b : Nat) : a8 a b = (a &&& b) % 2 ^ 8 := and_double a4_eq a b
theorem a16_eq (a b : Nat) : a16 a b = (a &&& b) % 2 ^ 16 := and_double a8_eq a b
theorem a32_eq (a b : Nat) : a32 a b = (a &&& b) % 2 ^ 32 := and_double a16_eq a b

/-- On words of 32 bits, `x32` and `a32` are the operations of `UInt32`. -/
theorem x32_spec (a b : UInt32) : x32 a.toNat b.toNat = (a ^^^ b).toNat := by
  rw [x32_eq, ← UInt32.toNat_xor]; exact Nat.mod_eq_of_lt (a ^^^ b).toNat_lt
theorem a32_spec (a b : UInt32) : a32 a.toNat b.toNat = (a &&& b).toNat := by
  rw [a32_eq, ← UInt32.toNat_and]; exact Nat.mod_eq_of_lt (a &&& b).toNat_lt

theorem rot_lit (a n : UInt32) (k : Nat) (h : n.toNat = k) (h0 : 0 < k) (h1 : k < 32) : rot a.toNat k = (rotr a n).toNat := by
  subst h; exact rot_spec a n h0 h1
theorem shr_lit (a n : UInt32) (k : Nat) (h : n.toNat = k) (h1 : k < 32) : Nat.shiftRight a.toNat k = (a >>> n).toNat := by
  subst h; rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt h1]; rfl

theorem bs0_spec (a : UInt32) : bs0 a.toNat = (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22).toNat := by
  unfold bs0
  rw [rot_lit a 2 (nat_lit 2) rfl (by decide) (by decide), rot_lit a 13 (nat_lit 13) rfl (by decide) (by decide),
    rot_lit a 22 (nat_lit 22) rfl (by decide) (by decide), x32_spec, x32_spec]
theorem bs1_spec (a : UInt32) : bs1 a.toNat = (rotr a 6 ^^^ rotr a 11 ^^^ rotr a 25).toNat := by
  unfold bs1
  rw [rot_lit a 6 (nat_lit 6) rfl (by decide) (by decide), rot_lit a 11 (nat_lit 11) rfl (by decide) (by decide),
    rot_lit a 25 (nat_lit 25) rfl (by decide) (by decide), x32_spec, x32_spec]
theorem ss0_spec (a : UInt32) : ss0 a.toNat = (rotr a 7 ^^^ rotr a 18 ^^^ (a >>> 3)).toNat := by
  unfold ss0
  rw [rot_lit a 7 (nat_lit 7) rfl (by decide) (by decide), rot_lit a 18 (nat_lit 18) rfl (by decide) (by decide),
    shr_lit a 3 (nat_lit 3) rfl (by decide),
    x32_spec, x32_spec]
theorem ss1_spec (a : UInt32) : ss1 a.toNat = (rotr a 17 ^^^ rotr a 19 ^^^ (a >>> 10)).toNat := by
  unfold ss1
  rw [rot_lit a 17 (nat_lit 17) rfl (by decide) (by decide), rot_lit a 19 (nat_lit 19) rfl (by decide) (by decide),
    shr_lit a 10 (nat_lit 10) rfl (by decide),
    x32_spec, x32_spec]

def stL (s : St) : List UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
/-- The number of a state and the next words of the schedule. -/
def rep (s : St) (w : List UInt32) : Nat := pack ((stL s ++ w).map (·.toNat))

theorem ch_spec (s : St) (w : List UInt32) : ch (rep s w) = ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)).toNat := by
  have hn : Nat.sub (Nat.sub (Nat.pow (nat_lit 2) (nat_lit 32)) (nat_lit 1)) s.e.toNat = (~~~s.e).toNat := by
    rw [UInt32.toNat_not]; rfl
  unfold ch rep
  rw [get_pack, get_pack, get_pack]
  show x32 (a32 s.e.toNat s.f.toNat) (a32 (Nat.sub (Nat.sub (Nat.pow (nat_lit 2) (nat_lit 32)) (nat_lit 1)) s.e.toNat) s.g.toNat) = _
  rw [hn, a32_spec, a32_spec, x32_spec]
theorem maj_spec (s : St) (w : List UInt32) : maj (rep s w) = ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)).toNat := by
  unfold maj rep
  rw [get_pack, get_pack, get_pack]
  show x32 (x32 (a32 s.a.toNat s.b.toNat) (a32 s.a.toNat s.c.toNat)) (a32 s.b.toNat s.c.toNat) = _
  rw [a32_spec, a32_spec, a32_spec, x32_spec, x32_spec]

theorem lo_add (a b : Nat) : lo (Nat.add a b) = (lo a + lo b) % 2 ^ 32 := Nat.add_mod a b _
theorem lo_toNat (x : UInt32) : lo x.toNat = x.toNat := Nat.mod_eq_of_lt x.toNat_lt
theorem lo_add' {a b : Nat} {x y : UInt32} (ha : lo a = x.toNat) (hb : lo b = y.toNat) : lo (Nat.add a b) = (x + y).toNat := by
  rw [lo_add, ha, hb, UInt32.toNat_add]

theorem t1_spec (s : St) (w : List UInt32) (k : UInt32) : lo (t1 (rep s w) k.toNat) =
    (s.h + (rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25) + ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + k + w.getD 0 0).toNat := by
  unfold t1
  rw [ch_spec, rep, get_pack, get_pack, get_pack]
  refine lo_add' (lo_add' (lo_add' (lo_add' (lo_toNat _) ?_) (lo_toNat _)) (lo_toNat _)) ?_
  · exact (congrArg lo (bs1_spec s.e)).trans (lo_toNat _)
  · refine (lo_toNat _).trans ?_
    cases w <;> rfl

theorem t2_spec (s : St) (w : List UInt32) : lo (t2 (rep s w)) =
    ((rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22) + ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))).toNat := by
  unfold t2
  rw [maj_spec, rep, get_pack]
  exact lo_add' ((congrArg lo (bs0_spec s.a)).trans (lo_toNat _)) (lo_toNat _)

theorem getD_st (s : St) (w : List UInt32) (i : Nat) : (stL s ++ w).getD (i + 8) 0 = w.getD i 0 := by
  simp [stL]

theorem wnext_spec (s : St) (w : List UInt32) : lo (wnext (rep s w)) = (next w).toNat := by
  unfold wnext
  rw [rep, get_pack, get_pack, get_pack, get_pack, getD_st s w 0, getD_st s w 1, getD_st s w 9, getD_st s w 14, ss0_spec, ss1_spec]
  exact lo_add' (lo_add' (lo_add' (lo_toNat _) (lo_toNat _)) (lo_toNat _)) (lo_toNat _)

/-- **One round** is the round of `WordArr` with the next word of its schedule. -/
theorem round_spec (s : St) (w : List UInt32) (hw : w.length = 16) (k : UInt32) :
    round (rep s w) k.toNat = rep (WordArr.round s k (w.getD 0 0)) (w.drop 1 ++ [next w]) := by
  have h1 : lo (Nat.add (t1 (rep s w) k.toNat) (t2 (rep s w))) = _ := lo_add' (t1_spec s w k) (t2_spec s w)
  have h2 : lo (Nat.add (get (rep s w) (nat_lit 3)) (t1 (rep s w) k.toNat)) = _ :=
    lo_add' ((congrArg lo (get_pack _ 3)).trans (lo_toNat _)) (t1_spec s w k)
  unfold round
  rw [h1, h2, wnext_spec]
  match w, hw with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _ =>
    simp only [rep, get_pack]
    rfl

/-! ## The 64 rounds -/

theorem rounds_spec (ks : List UInt32) (s : St) (w : List UInt32) (hw : w.length = 16) :
    ∃ w' : List UInt32, w'.length = 16 ∧ (ks.map (·.toNat)).foldl round (rep s w) = rep (WordArr.rounds ks w s) w' := by
  induction ks generalizing s w with
  | nil => exact ⟨w, hw, by rw [List.map_nil, List.foldl_nil, WordArr.rounds]⟩
  | cons k ks ih =>
    have hl : (w.drop 1 ++ [next w]).length = 16 := by simp [hw]
    obtain ⟨w', h1, h2⟩ := ih (WordArr.round s k (w.getD 0 0)) (w.drop 1 ++ [next w]) hl
    refine ⟨w', h1, ?_⟩
    rw [List.map_cons, List.foldl_cons, round_spec s w hw, h2, WordArr.rounds]

theorem fold8 (f : Nat → Nat → Nat) (x a b c d e g h i : Nat) :
    [a, b, c, d, e, g, h, i].foldl f x = f (f (f (f (f (f (f (f x a) b) c) d) e) g) h) i := rfl

section
attribute [local irreducible] round hx
def ks0 : List Nat := [k% 0x428a2f98, k% 0x71374491, k% 0xb5c0fbcf, k% 0xe9b5dba5, k% 0x3956c25b, k% 0x59f111f1, k% 0x923f82a4, k% 0xab1c5ed5]
def ks1 : List Nat := [k% 0xd807aa98, k% 0x12835b01, k% 0x243185be, k% 0x550c7dc3, k% 0x72be5d74, k% 0x80deb1fe, k% 0x9bdc06a7, k% 0xc19bf174]
def ks2 : List Nat := [k% 0xe49b69c1, k% 0xefbe4786, k% 0x0fc19dc6, k% 0x240ca1cc, k% 0x2de92c6f, k% 0x4a7484aa, k% 0x5cb0a9dc, k% 0x76f988da]
def ks3 : List Nat := [k% 0x983e5152, k% 0xa831c66d, k% 0xb00327c8, k% 0xbf597fc7, k% 0xc6e00bf3, k% 0xd5a79147, k% 0x06ca6351, k% 0x14292967]
def ks4 : List Nat := [k% 0x27b70a85, k% 0x2e1b2138, k% 0x4d2c6dfc, k% 0x53380d13, k% 0x650a7354, k% 0x766a0abb, k% 0x81c2c92e, k% 0x92722c85]
def ks5 : List Nat := [k% 0xa2bfe8a1, k% 0xa81a664b, k% 0xc24b8b70, k% 0xc76c51a3, k% 0xd192e819, k% 0xd6990624, k% 0xf40e3585, k% 0x106aa070]
def ks6 : List Nat := [k% 0x19a4c116, k% 0x1e376c08, k% 0x2748774c, k% 0x34b0bcb5, k% 0x391c0cb3, k% 0x4ed8aa4a, k% 0x5b9cca4f, k% 0x682e6ff3]
def ks7 : List Nat := [k% 0x748f82ee, k% 0x78a5636f, k% 0x84c87814, k% 0x8cc70208, k% 0x90befffa, k% 0xa4506ceb, k% 0xbef9a3f7, k% 0xc67178f2]

theorem K_eq : WordArr.K.map (·.toNat) = ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ (ks4 ++ (ks5 ++ (ks6 ++ ks7)))))) := by decide +kernel

theorem rs0_eq (x : Nat) : rs0 x = ks0.foldl round x := by rw [ks0, fold8, rs0]
theorem rs1_eq (x : Nat) : rs1 x = ks1.foldl round x := by rw [ks1, fold8, rs1]
theorem rs2_eq (x : Nat) : rs2 x = ks2.foldl round x := by rw [ks2, fold8, rs2]
theorem rs3_eq (x : Nat) : rs3 x = ks3.foldl round x := by rw [ks3, fold8, rs3]
theorem rs4_eq (x : Nat) : rs4 x = ks4.foldl round x := by rw [ks4, fold8, rs4]
theorem rs5_eq (x : Nat) : rs5 x = ks5.foldl round x := by rw [ks5, fold8, rs5]
theorem rs6_eq (x : Nat) : rs6 x = ks6.foldl round x := by rw [ks6, fold8, rs6]
theorem rs7_eq (x : Nat) : rs7 x = ks7.foldl round x := by rw [ks7, fold8, rs7]
end

theorem rs_eq (x : Nat) : rs7 (rs6 (rs5 (rs4 (rs3 (rs2 (rs1 (rs0 x))))))) = (WordArr.K.map (·.toNat)).foldl round x := by
  rw [rs0_eq, rs1_eq, rs2_eq, rs3_eq, rs4_eq, rs5_eq, rs6_eq, rs7_eq, K_eq]
  simp only [List.foldl_append]

/-! ## The domain -/

/-- `x` has `n` words of 32 bits and a top word 1. -/
def okN : Nat → Nat → Prop
  | 0, x => x = 1
  | n + 1, x => x % 2 ^ 64 < 2 ^ 32 ∧ okN n (x / 2 ^ 64)

def nrm : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, x => cat (lo x) (nrm n (x / 2 ^ 64))

theorem nrm_iff : ∀ n x, x = nrm n x ↔ okN n x
  | 0, x => Iff.rfl
  | n + 1, x => by
    have ih := nrm_iff n (x / 2 ^ 64)
    show x = x % 2 ^ 32 + 2 ^ 64 * nrm n (x / 2 ^ 64) ↔ _ ∧ _
    rw [← ih]
    generalize nrm n (x / 2 ^ 64) = r
    omega

theorem and_high {w : Nat} (hw : w < 2 ^ 64) : w &&& 0xffffffff00000000 = 0 ↔ w < 2 ^ 32 := by
  have h1 : (w &&& 0xffffffff00000000) >>> 32 = w >>> 32 := by
    rw [Nat.shiftRight_and_distrib, show 0xffffffff00000000 >>> 32 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    omega
  have h2 : (w &&& 0xffffffff00000000) % 2 ^ 32 = 0 := by
    rw [Nat.and_mod_two_pow, show 0xffffffff00000000 % 2 ^ 32 = 0 from rfl, Nat.and_zero]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h1
  omega

theorem limb_ok (x : Nat) : (WordArr.limbW x 0 &&& ~~~(0xffffffff : UInt64) == 0) = decide (x % 2 ^ 64 < 2 ^ 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← and_high (Nat.mod_lt _ (by decide)), ← UInt64.toNat_inj,
    UInt64.toNat_and]
  show (x >>> (64 * 0)) % 2 ^ 64 &&& _ = 0 ↔ _
  rw [Nat.mul_zero, Nat.shiftRight_zero]
  exact Iff.rfl

theorem limb_succ (x i : Nat) : WordArr.limbW x (i + 1) = WordArr.limbW (x / 2 ^ 64) i := by
  unfold WordArr.limbW
  rw [Nat.mul_add, Nat.add_comm (64 * i), Nat.mul_one, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 64]

theorem arrOk_iff : ∀ n x, WordArr.arrOk n 0xffffffff x = true ↔ okN n x
  | 0, x => by simp [WordArr.arrOk, okN]
  | n + 1, x => by
    have ih := arrOk_iff n (x / 2 ^ 64)
    rw [okN, ← ih, WordArr.arrOk, WordArr.arrOk, List.range_succ_eq_map, List.all_cons, List.all_map, limb_ok,
      show x >>> (64 * (n + 1)) = (x / 2 ^ 64) >>> (64 * n) by
        rw [Nat.mul_add, Nat.add_comm (64 * n), Nat.mul_one, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 64]]
    simp only [Function.comp_def, Nat.succ_eq_add_one, limb_succ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem get_zero (x : Nat) : get x 0 = lo x := by
  show (x >>> (64 * 0)) % 2 ^ 32 = _
  rw [Nat.mul_zero]; rfl

theorem get_succ (x i : Nat) : get x (i + 1) = get (x / 2 ^ 64) i := by
  show (x >>> (64 * (i + 1))) % 2 ^ 32 = ((x / 2 ^ 64) >>> (64 * i)) % 2 ^ 32
  rw [Nat.mul_add, Nat.add_comm (64 * i), Nat.mul_one, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 64]

theorem nrm_get : ∀ n x, nrm n x = ((List.range n).map (get x)).foldr cat 1
  | 0, _ => rfl
  | n + 1, x => by
    rw [nrm, nrm_get n, List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map, get_zero]
    refine congrArg (fun l => cat (lo x) (List.foldr cat 1 l)) (List.map_congr_left fun i _ => (get_succ x i).symm)

theorem foldr8 (f : Nat → Nat → Nat) (g : Nat → Nat) (z : Nat) : ((List.range 8).map g).foldr f z =
    f (g (nat_lit 0)) (f (g (nat_lit 1)) (f (g (nat_lit 2)) (f (g (nat_lit 3)) (f (g (nat_lit 4)) (f (g (nat_lit 5))
      (f (g (nat_lit 6)) (f (g (nat_lit 7)) z))))))) := rfl
theorem foldr16 (f : Nat → Nat → Nat) (g : Nat → Nat) (z : Nat) : ((List.range 16).map g).foldr f z =
    f (g (nat_lit 0)) (f (g (nat_lit 1)) (f (g (nat_lit 2)) (f (g (nat_lit 3)) (f (g (nat_lit 4)) (f (g (nat_lit 5))
      (f (g (nat_lit 6)) (f (g (nat_lit 7)) (f (g (nat_lit 8)) (f (g (nat_lit 9)) (f (g (nat_lit 10)) (f (g (nat_lit 11))
        (f (g (nat_lit 12)) (f (g (nat_lit 13)) (f (g (nat_lit 14)) (f (g (nat_lit 15)) z))))))))))))))) := rfl
theorem nrm8_eq (x : Nat) : nrm8 x = nrm 8 x := by rw [nrm_get, foldr8, nrm8]
theorem nrm16_eq (x : Nat) : nrm16 x = nrm 16 x := by rw [nrm_get, foldr16, nrm16]

theorem guard_eq (h w a b : Nat) (P : Prop) [Decidable P] (hP : P ↔ h = a ∧ w = b) :
    Nat.sub 1 (Nat.add (dist h a) (dist w b)) = if P then 1 else 0 := by
  show 1 - ((h - a + (a - h)) + (w - b + (b - w))) = _
  split <;> rename_i hp <;> rw [hP] at hp <;> omega

/-! ## The arguments and the result -/

theorem limb32 (x i : Nat) : (WordArr.limbW x i).toUInt32.toNat = get x i := by
  show (x >>> (64 * i)) % 2 ^ 64 % 2 ^ 32 = _ % 2 ^ 32
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- The words of an argument, at 32 bits. -/
def ws (n x : Nat) : List UInt32 := (List.range n).map fun i => (WordArr.limbW x i).toUInt32

theorem unpack_ws (n x : Nat) : (WordArr.unpackW n x).toList.map (·.toUInt32) = ws n x := by
  apply List.ext_getElem <;> simp [WordArr.unpackW, ws]

theorem start_spec (h w : Nat) : start h w = rep ⟨(ws 8 h).getD 0 0, (ws 8 h).getD 1 0, (ws 8 h).getD 2 0, (ws 8 h).getD 3 0,
    (ws 8 h).getD 4 0, (ws 8 h).getD 5 0, (ws 8 h).getD 6 0, (ws 8 h).getD 7 0⟩ (ws 16 w) := by
  show _ = pack [(WordArr.limbW h 0).toUInt32.toNat, (WordArr.limbW h 1).toUInt32.toNat, (WordArr.limbW h 2).toUInt32.toNat,
    (WordArr.limbW h 3).toUInt32.toNat, (WordArr.limbW h 4).toUInt32.toNat, (WordArr.limbW h 5).toUInt32.toNat,
    (WordArr.limbW h 6).toUInt32.toNat, (WordArr.limbW h 7).toUInt32.toNat,
    (WordArr.limbW w 0).toUInt32.toNat, (WordArr.limbW w 1).toUInt32.toNat, (WordArr.limbW w 2).toUInt32.toNat,
    (WordArr.limbW w 3).toUInt32.toNat, (WordArr.limbW w 4).toUInt32.toNat, (WordArr.limbW w 5).toUInt32.toNat,
    (WordArr.limbW w 6).toUInt32.toNat, (WordArr.limbW w 7).toUInt32.toNat, (WordArr.limbW w 8).toUInt32.toNat,
    (WordArr.limbW w 9).toUInt32.toNat, (WordArr.limbW w 10).toUInt32.toNat, (WordArr.limbW w 11).toUInt32.toNat,
    (WordArr.limbW w 12).toUInt32.toNat, (WordArr.limbW w 13).toUInt32.toNat, (WordArr.limbW w 14).toUInt32.toNat,
    (WordArr.limbW w 15).toUInt32.toNat]
  simp only [limb32, pack, start]

theorem packW_cons (w : UInt64) (l : List UInt64) : WordArr.packW (w :: l) = cat w.toNat (WordArr.packW l) := rfl
theorem packW_nil : WordArr.packW [] = nat_lit 1 := rfl

theorem fin_spec (h : Nat) (s : St) (w : List UInt32) : fin h (rep s w) = WordArr.packW
    [((ws 8 h).getD 0 0 + s.a).toUInt64, ((ws 8 h).getD 1 0 + s.b).toUInt64, ((ws 8 h).getD 2 0 + s.c).toUInt64,
     ((ws 8 h).getD 3 0 + s.d).toUInt64, ((ws 8 h).getD 4 0 + s.e).toUInt64, ((ws 8 h).getD 5 0 + s.f).toUInt64,
     ((ws 8 h).getD 6 0 + s.g).toUInt64, ((ws 8 h).getD 7 0 + s.h).toUInt64] := by
  have key : ∀ i (v : UInt32), (stL s ++ w).getD i 0 = v → (ws 8 h).getD i 0 = (WordArr.limbW h i).toUInt32 →
      lo (Nat.add (get h i) (get (rep s w) i)) = ((ws 8 h).getD i 0 + v).toUInt64.toNat := fun i v e e' => by
    rw [rep, get_pack, e, e', ← limb32, UInt32.toNat_toUInt64]
    exact lo_add' (lo_toNat _) (lo_toNat _)
  unfold fin
  rw [key 0 s.a rfl rfl, key 1 s.b rfl rfl, key 2 s.c rfl rfl, key 3 s.d rfl rfl, key 4 s.e rfl rfl, key 5 s.f rfl rfl,
    key 6 s.g rfl rfl, key 7 s.h rfl rfl]
  simp only [packW_cons, packW_nil]

theorem vec8 (a b c d e f g h : UInt32) : (Vector.map (fun x => x.toUInt64) #v[a, b, c, d, e, f, g, h]).toList =
    [a.toUInt64, b.toUInt64, c.toUInt64, d.toUInt64, e.toUInt64, f.toUInt64, g.toUInt64, h.toUInt64] := by simp

theorem mul_one' (x : Nat) : Nat.mul 1 x = x := Nat.one_mul x
theorem mul_zero' (x : Nat) : Nat.mul 0 x = 0 := Nat.zero_mul x

/-- **The block step on numbers is the block step on words**, with 0 for an argument that is no array of its length. -/
theorem absorb_eq (h w : Nat) : absorb h w = WordArr.absorbL [h, w] := by
  unfold absorb
  rw [guard_eq h w (nrm8 h) (nrm16 w) ((WordArr.arrOk 8 0xffffffff h && WordArr.arrOk 16 0xffffffff w) = true) (by
    rw [Bool.and_eq_true, arrOk_iff, arrOk_iff, nrm8_eq, nrm16_eq, nrm_iff, nrm_iff])]
  obtain ⟨w', -, hr⟩ := rounds_spec WordArr.K ⟨(ws 8 h).getD 0 0, (ws 8 h).getD 1 0, (ws 8 h).getD 2 0, (ws 8 h).getD 3 0,
    (ws 8 h).getD 4 0, (ws 8 h).getD 5 0, (ws 8 h).getD 6 0, (ws 8 h).getD 7 0⟩ (ws 16 w) (by simp [ws])
  rw [rs_eq, start_spec, hr, fin_spec]
  simp only [WordArr.absorbL, WordArr.shaArgs, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
    List.map_cons, List.map_nil, WordArr.absorb, List.getD_cons_zero, List.getD_cons_succ, unpack_ws]
  split
  · rw [mul_one']
    unfold WordArr.step
    rw [vec8]
  · rw [mul_zero']

end AsmNat.ShaN

/-- **The block step of SHA-256 on numbers**: the state `h` of 8 words, the block `w` of 16 words, and 0 if one of them is no such
array. The linked function is a stub that hands the words of both to a kernel (`PureVeir/Proof/Prim/NumStub.lean`). -/
@[extern "prim_sha256_absorb"]
def Prim.sha256Absorb (h w : Nat) : Nat := AsmNat.ShaN.absorb h w

/-- Its meaning on words. -/
theorem Prim.sha256Absorb_eq (h w : Nat) : Prim.sha256Absorb h w = AsmNat.WordArr.absorbL [h, w] := AsmNat.ShaN.absorb_eq h w
