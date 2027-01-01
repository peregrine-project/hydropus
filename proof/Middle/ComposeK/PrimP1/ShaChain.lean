import Middle.ComposeK.PrimP1.Chain
import Asm.Nat.ShaNat

/-!
# The chain of definitions of the block step of SHA-256

The table for `Chain.lean`: the seven operations on `Nat` that the definitions of `Asm/Nat/ShaNat.lean` use, then these definitions in their order,
each with its body as a term. `shaChain_ok` and `shaChain_f` are the conditions on the terms that do not depend on a program.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.MachineEnv
open Metalean (EnvWF)

namespace Middle.Prim.Chain.Sha

/-- The operations on `Nat` below the chain. -/
def baseOps : List NatOp := [opAdd, opMul, opSub, opMod, opPow, opShiftRight, opShiftLeft]

def fn1 (n : Name) (f : Nat → Nat) : NatOp := opN n 1 fun xs => f (xs.getD 0 0)
def fn2 (n : Name) (f : Nat → Nat → Nat) : NatOp := opN n 2 fun xs => f (xs.getD 0 0) (xs.getD 1 0)

/-- The definitions of the chain. -/
def shaFns : List NatOp :=
  [fn2 ``ShaN.hx ShaN.hx, fn1 ``ShaN.lo ShaN.lo, fn2 ``ShaN.get ShaN.get, fn2 ``ShaN.cat ShaN.cat, fn2 ``ShaN.rot ShaN.rot,
   fn2 ``ShaN.x1 ShaN.x1, fn2 ``ShaN.x2 ShaN.x2, fn2 ``ShaN.x4 ShaN.x4, fn2 ``ShaN.x8 ShaN.x8, fn2 ``ShaN.x16 ShaN.x16,
   fn2 ``ShaN.x32 ShaN.x32, fn2 ``ShaN.a1 ShaN.a1, fn2 ``ShaN.a2 ShaN.a2, fn2 ``ShaN.a4 ShaN.a4, fn2 ``ShaN.a8 ShaN.a8,
   fn2 ``ShaN.a16 ShaN.a16, fn2 ``ShaN.a32 ShaN.a32,
   fn1 ``ShaN.bs0 ShaN.bs0, fn1 ``ShaN.bs1 ShaN.bs1, fn1 ``ShaN.ss0 ShaN.ss0, fn1 ``ShaN.ss1 ShaN.ss1, fn1 ``ShaN.ch ShaN.ch,
   fn1 ``ShaN.maj ShaN.maj, fn2 ``ShaN.t1 ShaN.t1, fn1 ``ShaN.t2 ShaN.t2, fn1 ``ShaN.wnext ShaN.wnext, fn2 ``ShaN.round ShaN.round,
   fn1 ``ShaN.rs0 ShaN.rs0, fn1 ``ShaN.rs1 ShaN.rs1, fn1 ``ShaN.rs2 ShaN.rs2, fn1 ``ShaN.rs3 ShaN.rs3, fn1 ``ShaN.rs4 ShaN.rs4,
   fn1 ``ShaN.rs5 ShaN.rs5, fn1 ``ShaN.rs6 ShaN.rs6, fn1 ``ShaN.rs7 ShaN.rs7, fn2 ``ShaN.start ShaN.start, fn2 ``ShaN.fin ShaN.fin,
   fn1 ``ShaN.nrm8 ShaN.nrm8, fn1 ``ShaN.nrm16 ShaN.nrm16, fn2 ``ShaN.dist ShaN.dist, fn2 ``ShaN.absorb ShaN.absorb, opSha256Absorb]

def shaT : List NatOp := baseOps ++ shaFns

/-! ## The bodies -/

section
local notation "x₀" => KT.arg 0
local notation "x₁" => KT.arg 1
local notation "add" => KT.bin 0
local notation "mul" => KT.bin 1
local notation "sub" => KT.bin 2
local notation "mod" => KT.bin 3
local notation "pow" => KT.bin 4
local notation "shr" => KT.bin 5
local notation "shl" => KT.bin 6
local notation "lo" => KT.un 8
local notation "cat" => KT.bin 10
local notation "xor'" => KT.bin 17
local notation "land" => KT.bin 23
local notation "round" => KT.bin 33
/-- The word `i` of a term. -/
local macro "g% " a:term:max i:num : term => `(KT.bin 9 $a (KT.lit $i))
local macro "rot% " a:term:max i:num : term => `(KT.bin 11 $a (KT.lit $i))
/-- The operation on `2 n` bits from the operation `o` on `n` bits. -/
local macro "dbl% " o:num n:num : term =>
  `(KT.bin 0 (KT.bin $o (KT.arg 0) (KT.arg 1)) (KT.bin 1 (KT.bin 4 (KT.lit 2) (KT.lit $n))
    (KT.bin $o (KT.bin 5 (KT.arg 0) (KT.lit $n)) (KT.bin 5 (KT.arg 1) (KT.lit $n)))))

open Lean in
/-- A number of 32 bits by its 8 hexadecimal digits. -/
local macro "d% " n:num : term => do
  let v := n.getNat
  let digit (i : Nat) : TSyntax `term := quote (v / 16 ^ (7 - i) % 16)
  let q := digit 0
  let mut t ← `(term| (KT.lit $q))
  for i in [1:8] do
    let q := digit i
    t ← `(term| (KT.bin 7 $t (KT.lit $q)))
  return t

def eHx : KT := add (mul x₀ (.lit 16)) x₁
def eLo : KT := mod x₀ (pow (.lit 2) (.lit 32))
def eGet : KT := lo (shr x₀ (mul (.lit 64) x₁))
def eCat : KT := add x₀ (mul (pow (.lit 2) (.lit 64)) x₁)
def eRot : KT := lo (add (shr x₀ x₁) (shl x₀ (sub (.lit 32) x₁)))
def eX1 : KT := mod (add x₀ x₁) (.lit 2)
def eX2 : KT := dbl% 12 1
def eX4 : KT := dbl% 13 2
def eX8 : KT := dbl% 14 4
def eX16 : KT := dbl% 15 8
def eX32 : KT := dbl% 16 16
def eA1 : KT := mul (mod x₀ (.lit 2)) (mod x₁ (.lit 2))
def eA2 : KT := dbl% 18 1
def eA4 : KT := dbl% 19 2
def eA8 : KT := dbl% 20 4
def eA16 : KT := dbl% 21 8
def eA32 : KT := dbl% 22 16
def eBs0 : KT := xor' (xor' (rot% x₀ 2) (rot% x₀ 13)) (rot% x₀ 22)
def eBs1 : KT := xor' (xor' (rot% x₀ 6) (rot% x₀ 11)) (rot% x₀ 25)
def eSs0 : KT := xor' (xor' (rot% x₀ 7) (rot% x₀ 18)) (shr x₀ (.lit 3))
def eSs1 : KT := xor' (xor' (rot% x₀ 17) (rot% x₀ 19)) (shr x₀ (.lit 10))
def eCh : KT := xor' (land (g% x₀ 4) (g% x₀ 5)) (land (sub (sub (pow (.lit 2) (.lit 32)) (.lit 1)) (g% x₀ 4)) (g% x₀ 6))
def eMaj : KT := xor' (xor' (land (g% x₀ 0) (g% x₀ 1)) (land (g% x₀ 0) (g% x₀ 2))) (land (g% x₀ 1) (g% x₀ 2))
def eT1 : KT := add (add (add (add (g% x₀ 7) (.un 25 (g% x₀ 4))) (.un 28 x₀)) x₁) (g% x₀ 8)
def eT2 : KT := add (.un 24 (g% x₀ 0)) (.un 29 x₀)
def eWnext : KT := add (add (add (g% x₀ 8) (.un 26 (g% x₀ 9))) (g% x₀ 17)) (.un 27 (g% x₀ 22))
def eRound : KT :=
  cat (lo (add (.bin 30 x₀ x₁) (.un 31 x₀))) (cat (g% x₀ 0) (cat (g% x₀ 1) (cat (g% x₀ 2)
    (cat (lo (add (g% x₀ 3) (.bin 30 x₀ x₁))) (cat (g% x₀ 4) (cat (g% x₀ 5) (cat (g% x₀ 6)
      (cat (g% x₀ 9) (cat (g% x₀ 10) (cat (g% x₀ 11) (cat (g% x₀ 12) (cat (g% x₀ 13) (cat (g% x₀ 14) (cat (g% x₀ 15) (cat (g% x₀ 16)
        (cat (g% x₀ 17) (cat (g% x₀ 18) (cat (g% x₀ 19) (cat (g% x₀ 20) (cat (g% x₀ 21) (cat (g% x₀ 22) (cat (g% x₀ 23)
          (cat (lo (.un 32 x₀)) (.lit 0))))))))))))))))))))))))
/-! Eight rounds: the term is a fold over the constants, which computes to the nested term of the body. -/
def dks0 : List KT := [d% 0x428a2f98, d% 0x71374491, d% 0xb5c0fbcf, d% 0xe9b5dba5, d% 0x3956c25b, d% 0x59f111f1, d% 0x923f82a4, d% 0xab1c5ed5]
def dks1 : List KT := [d% 0xd807aa98, d% 0x12835b01, d% 0x243185be, d% 0x550c7dc3, d% 0x72be5d74, d% 0x80deb1fe, d% 0x9bdc06a7, d% 0xc19bf174]
def dks2 : List KT := [d% 0xe49b69c1, d% 0xefbe4786, d% 0x0fc19dc6, d% 0x240ca1cc, d% 0x2de92c6f, d% 0x4a7484aa, d% 0x5cb0a9dc, d% 0x76f988da]
def dks3 : List KT := [d% 0x983e5152, d% 0xa831c66d, d% 0xb00327c8, d% 0xbf597fc7, d% 0xc6e00bf3, d% 0xd5a79147, d% 0x06ca6351, d% 0x14292967]
def dks4 : List KT := [d% 0x27b70a85, d% 0x2e1b2138, d% 0x4d2c6dfc, d% 0x53380d13, d% 0x650a7354, d% 0x766a0abb, d% 0x81c2c92e, d% 0x92722c85]
def dks5 : List KT := [d% 0xa2bfe8a1, d% 0xa81a664b, d% 0xc24b8b70, d% 0xc76c51a3, d% 0xd192e819, d% 0xd6990624, d% 0xf40e3585, d% 0x106aa070]
def dks6 : List KT := [d% 0x19a4c116, d% 0x1e376c08, d% 0x2748774c, d% 0x34b0bcb5, d% 0x391c0cb3, d% 0x4ed8aa4a, d% 0x5b9cca4f, d% 0x682e6ff3]
def dks7 : List KT := [d% 0x748f82ee, d% 0x78a5636f, d% 0x84c87814, d% 0x8cc70208, d% 0x90befffa, d% 0xa4506ceb, d% 0xbef9a3f7, d% 0xc67178f2]
def eRs0 : KT := dks0.foldl round x₀
def eRs1 : KT := dks1.foldl round x₀
def eRs2 : KT := dks2.foldl round x₀
def eRs3 : KT := dks3.foldl round x₀
def eRs4 : KT := dks4.foldl round x₀
def eRs5 : KT := dks5.foldl round x₀
def eRs6 : KT := dks6.foldl round x₀
def eRs7 : KT := dks7.foldl round x₀
def eStart : KT :=
  cat (g% x₀ 0) (cat (g% x₀ 1) (cat (g% x₀ 2) (cat (g% x₀ 3) (cat (g% x₀ 4) (cat (g% x₀ 5) (cat (g% x₀ 6) (cat (g% x₀ 7)
    (cat (g% x₁ 0) (cat (g% x₁ 1) (cat (g% x₁ 2) (cat (g% x₁ 3) (cat (g% x₁ 4) (cat (g% x₁ 5) (cat (g% x₁ 6) (cat (g% x₁ 7)
      (cat (g% x₁ 8) (cat (g% x₁ 9) (cat (g% x₁ 10) (cat (g% x₁ 11) (cat (g% x₁ 12) (cat (g% x₁ 13) (cat (g% x₁ 14) (cat (g% x₁ 15)
        (.lit 0))))))))))))))))))))))))
def eFin : KT :=
  cat (lo (add (g% x₀ 0) (g% x₁ 0))) (cat (lo (add (g% x₀ 1) (g% x₁ 1))) (cat (lo (add (g% x₀ 2) (g% x₁ 2)))
    (cat (lo (add (g% x₀ 3) (g% x₁ 3))) (cat (lo (add (g% x₀ 4) (g% x₁ 4))) (cat (lo (add (g% x₀ 5) (g% x₁ 5)))
      (cat (lo (add (g% x₀ 6) (g% x₁ 6))) (cat (lo (add (g% x₀ 7) (g% x₁ 7))) (.lit 1))))))))
def eNrm8 : KT :=
  cat (g% x₀ 0) (cat (g% x₀ 1) (cat (g% x₀ 2) (cat (g% x₀ 3) (cat (g% x₀ 4) (cat (g% x₀ 5) (cat (g% x₀ 6) (cat (g% x₀ 7) (.lit 1))))))))
def eNrm16 : KT :=
  cat (g% x₀ 0) (cat (g% x₀ 1) (cat (g% x₀ 2) (cat (g% x₀ 3) (cat (g% x₀ 4) (cat (g% x₀ 5) (cat (g% x₀ 6) (cat (g% x₀ 7)
    (cat (g% x₀ 8) (cat (g% x₀ 9) (cat (g% x₀ 10) (cat (g% x₀ 11) (cat (g% x₀ 12) (cat (g% x₀ 13) (cat (g% x₀ 14) (cat (g% x₀ 15)
      (.lit 1))))))))))))))))
def eDist : KT := add (sub x₀ x₁) (sub x₁ x₀)
def eAbsorb : KT :=
  mul (sub (.lit 1) (add (.bin 46 x₀ (.un 44 x₀)) (.bin 46 x₁ (.un 45 x₁))))
    (.bin 43 x₀ (.un 41 (.un 40 (.un 39 (.un 38 (.un 37 (.un 36 (.un 35 (.un 34 (.bin 42 x₀ x₁))))))))))
/-- The primitive itself. -/
def ePrim : KT := .bin 47 x₀ x₁
end

/-- The bodies of the chain. -/
def shaEs : List KT :=
  [eHx, eLo, eGet, eCat, eRot, eX1, eX2, eX4, eX8, eX16, eX32, eA1, eA2, eA4, eA8, eA16, eA32, eBs0, eBs1, eSs0, eSs1, eCh, eMaj, eT1, eT2, eWnext, eRound, eRs0, eRs1, eRs2, eRs3, eRs4, eRs5, eRs6, eRs7,
   eStart, eFin, eNrm8, eNrm16, eDist, eAbsorb, ePrim]

/-- The terms use earlier operations only, with the right numbers of arguments. -/
theorem shaChain_ok : ∀ i < shaEs.length, (shaEs.getD i (.lit 0)).okB shaT (7 + i) = true := by decide +kernel

/-- The computed form of `shaChain_f`, at one list of arguments: a test. -/
def fTest (xs : List Nat) : Bool :=
  (List.range shaEs.length).all fun i =>
    let op := opAt shaT (7 + i)
    Comp.natOf (op.f (xs.take op.ar)) == (shaEs.getD i (.lit 0)).eval shaT (xs.take op.ar)

#guard fTest [123456789 ^ 60, 987654321 ^ 41]

/-! ## The values of the terms -/

section Values
variable (xs : List Nat) (a b : KT)

local macro "ev2% " o:num f:ident : term => `(KT.eval shaT xs (.bin $o a b) = $f (a.eval shaT xs) (b.eval shaT xs))
local macro "ev1% " o:num f:ident : term => `(KT.eval shaT xs (.un $o a) = $f (a.eval shaT xs))

theorem v0 : ev2% 0 Nat.add := rfl
theorem v1 : ev2% 1 Nat.mul := rfl
theorem v2 : ev2% 2 Nat.sub := rfl
theorem v3 : ev2% 3 Nat.mod := rfl
theorem v4 : ev2% 4 Nat.pow := rfl
theorem v5 : ev2% 5 Nat.shiftRight := rfl
theorem v6 : ev2% 6 Nat.shiftLeft := rfl
theorem v7 : ev2% 7 ShaN.hx := rfl
theorem v8 : ev1% 8 ShaN.lo := rfl
theorem v9 : ev2% 9 ShaN.get := rfl
theorem v10 : ev2% 10 ShaN.cat := rfl
theorem v11 : ev2% 11 ShaN.rot := rfl
theorem v12 : ev2% 12 ShaN.x1 := rfl
theorem v13 : ev2% 13 ShaN.x2 := rfl
theorem v14 : ev2% 14 ShaN.x4 := rfl
theorem v15 : ev2% 15 ShaN.x8 := rfl
theorem v16 : ev2% 16 ShaN.x16 := rfl
theorem v17 : ev2% 17 ShaN.x32 := rfl
theorem v18 : ev2% 18 ShaN.a1 := rfl
theorem v19 : ev2% 19 ShaN.a2 := rfl
theorem v20 : ev2% 20 ShaN.a4 := rfl
theorem v21 : ev2% 21 ShaN.a8 := rfl
theorem v22 : ev2% 22 ShaN.a16 := rfl
theorem v23 : ev2% 23 ShaN.a32 := rfl
theorem v24 : ev1% 24 ShaN.bs0 := rfl
theorem v25 : ev1% 25 ShaN.bs1 := rfl
theorem v26 : ev1% 26 ShaN.ss0 := rfl
theorem v27 : ev1% 27 ShaN.ss1 := rfl
theorem v28 : ev1% 28 ShaN.ch := rfl
theorem v29 : ev1% 29 ShaN.maj := rfl
theorem v30 : ev2% 30 ShaN.t1 := rfl
theorem v31 : ev1% 31 ShaN.t2 := rfl
theorem v32 : ev1% 32 ShaN.wnext := rfl
theorem v33 : ev2% 33 ShaN.round := rfl
theorem v34 : ev1% 34 ShaN.rs0 := rfl
theorem v35 : ev1% 35 ShaN.rs1 := rfl
theorem v36 : ev1% 36 ShaN.rs2 := rfl
theorem v37 : ev1% 37 ShaN.rs3 := rfl
theorem v38 : ev1% 38 ShaN.rs4 := rfl
theorem v39 : ev1% 39 ShaN.rs5 := rfl
theorem v40 : ev1% 40 ShaN.rs6 := rfl
theorem v41 : ev1% 41 ShaN.rs7 := rfl
theorem v42 : ev2% 42 ShaN.start := rfl
theorem v43 : ev2% 43 ShaN.fin := rfl
theorem v44 : ev1% 44 ShaN.nrm8 := rfl
theorem v45 : ev1% 45 ShaN.nrm16 := rfl
theorem v46 : ev2% 46 ShaN.dist := rfl
theorem ev2 {o : Nat} {n : Name} {f : Nat → Nat → Nat} (h : opAt shaT o = fn2 n f) :
    KT.eval shaT xs (.bin o a b) = f (a.eval shaT xs) (b.eval shaT xs) := by
  show Comp.natOf ((opAt shaT o).f _) = _
  rw [h]; rfl
theorem h47 : opAt shaT 47 = fn2 ``ShaN.absorb ShaN.absorb := rfl
theorem v47 : ev2% 47 ShaN.absorb := ev2 xs a b h47
theorem vl (n : Nat) : KT.eval shaT xs (.lit n) = n := rfl
end Values

theorem va0 (x : Nat) (r : List Nat) : KT.eval shaT (x :: r) (.arg 0) = x := rfl
theorem va1 (x y : Nat) (r : List Nat) : KT.eval shaT (x :: y :: r) (.arg 1) = y := rfl

/-- What is to be shown of the definition `7 + i` with the term `e`. -/
def FOk (i : Nat) (e : KT) : Prop := ∀ xs, xs.length = (opAt shaT (7 + i)).ar → (opAt shaT (7 + i)).f xs = .nat (e.eval shaT xs)

theorem fOk1 {i : Nat} {e : KT} {n : Name} {f : Nat → Nat} (h : opAt shaT (7 + i) = fn1 n f) (hf : ∀ x, f x = e.eval shaT (x :: List.nil)) :
    FOk i e := by
  intro xs hl
  rw [h] at hl ⊢
  match xs, hl with
  | x :: List.nil, _ => exact congrArg NatRes.nat (hf x)

theorem fOk2 {i : Nat} {e : KT} {n : Name} {f : Nat → Nat → Nat} (h : opAt shaT (7 + i) = fn2 n f)
    (hf : ∀ x y, f x y = e.eval shaT (x :: y :: List.nil)) : FOk i e := by
  intro xs hl
  rw [h] at hl ⊢
  match xs, hl with
  | x :: y :: List.nil, _ => exact congrArg NatRes.nat (hf x y)

/-- The value of a body: its operations one by one, then the definition. Each step is recorded in the proof: else the kernel finds them again by
unfolding, which takes minutes. -/
local macro "body " d:ident e:ident : tactic => `(tactic| (
  simp (implicitDefEqProofs := false) only [$e:ident, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26,
    v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, vl, va0, va1]
  delta $d:ident
  with_reducible rfl))

theorem f0 : FOk 0 eHx := fOk2 rfl fun x y => by body ShaN.hx eHx
theorem f1 : FOk 1 eLo := fOk1 rfl fun x => by body ShaN.lo eLo
theorem f2 : FOk 2 eGet := fOk2 rfl fun x y => by body ShaN.get eGet
theorem f3 : FOk 3 eCat := fOk2 rfl fun x y => by body ShaN.cat eCat
theorem f4 : FOk 4 eRot := fOk2 rfl fun x y => by body ShaN.rot eRot
theorem f5 : FOk 5 eX1 := fOk2 rfl fun x y => by body ShaN.x1 eX1
theorem f6 : FOk 6 eX2 := fOk2 rfl fun x y => by body ShaN.x2 eX2
theorem f7 : FOk 7 eX4 := fOk2 rfl fun x y => by body ShaN.x4 eX4
theorem f8 : FOk 8 eX8 := fOk2 rfl fun x y => by body ShaN.x8 eX8
theorem f9 : FOk 9 eX16 := fOk2 rfl fun x y => by body ShaN.x16 eX16
theorem f10 : FOk 10 eX32 := fOk2 rfl fun x y => by body ShaN.x32 eX32
theorem f11 : FOk 11 eA1 := fOk2 rfl fun x y => by body ShaN.a1 eA1
theorem f12 : FOk 12 eA2 := fOk2 rfl fun x y => by body ShaN.a2 eA2
theorem f13 : FOk 13 eA4 := fOk2 rfl fun x y => by body ShaN.a4 eA4
theorem f14 : FOk 14 eA8 := fOk2 rfl fun x y => by body ShaN.a8 eA8
theorem f15 : FOk 15 eA16 := fOk2 rfl fun x y => by body ShaN.a16 eA16
theorem f16 : FOk 16 eA32 := fOk2 rfl fun x y => by body ShaN.a32 eA32
theorem f17 : FOk 17 eBs0 := fOk1 rfl fun x => by body ShaN.bs0 eBs0
theorem f18 : FOk 18 eBs1 := fOk1 rfl fun x => by body ShaN.bs1 eBs1
theorem f19 : FOk 19 eSs0 := fOk1 rfl fun x => by body ShaN.ss0 eSs0
theorem f20 : FOk 20 eSs1 := fOk1 rfl fun x => by body ShaN.ss1 eSs1
theorem f21 : FOk 21 eCh := fOk1 rfl fun x => by body ShaN.ch eCh
theorem f22 : FOk 22 eMaj := fOk1 rfl fun x => by body ShaN.maj eMaj
theorem f23 : FOk 23 eT1 := fOk2 rfl fun x y => by body ShaN.t1 eT1
theorem f24 : FOk 24 eT2 := fOk1 rfl fun x => by body ShaN.t2 eT2
theorem f25 : FOk 25 eWnext := fOk1 rfl fun x => by body ShaN.wnext eWnext
theorem f26 : FOk 26 eRound := fOk2 rfl fun x y => by body ShaN.round eRound

theorem eval_rounds (xs : List Nat) : ∀ (ks : List KT) (a : KT),
    (ks.foldl (KT.bin 33) a).eval shaT xs = (ks.map (KT.eval shaT xs)).foldl ShaN.round (a.eval shaT xs)
  | .nil, _ => rfl
  | k :: ks, a => by rw [List.foldl_cons, eval_rounds xs ks, List.map_cons, List.foldl_cons, v33]

/-- A term without arguments has one value. -/
theorem eval_lit8 (xs : List Nat) (a b c d e f g h : Nat) :
    KT.eval shaT xs (.bin 7 (.bin 7 (.bin 7 (.bin 7 (.bin 7 (.bin 7 (.bin 7 (.lit a) (.lit b)) (.lit c)) (.lit d)) (.lit e)) (.lit f)) (.lit g)) (.lit h)) =
      ShaN.hx (ShaN.hx (ShaN.hx (ShaN.hx (ShaN.hx (ShaN.hx (ShaN.hx a b) c) d) e) f) g) h := by
  simp only [v7, vl]

/-- Eight rounds, from the values of the constants. -/
theorem fRounds {i : Nat} {n : Name} {f : Nat → Nat} {ks : List KT} {ns : List Nat} (h : opAt shaT (7 + i) = fn1 n f)
    (hf : ∀ x, f x = ns.foldl ShaN.round x) (hk : ∀ xs, ks.map (KT.eval shaT xs) = ns) : FOk i (ks.foldl (KT.bin 33) (.arg 0)) :=
  fOk1 h fun x => by rw [hf, eval_rounds, hk, va0]

local macro "consts " d:ident k:ident : tactic => `(tactic| (
  intro xs
  simp only [$d:ident, $k:ident, List.map_cons, List.map_nil, eval_lit8]))

theorem f27 : FOk 27 eRs0 := fRounds rfl ShaN.rs0_eq (by consts dks0 ShaN.ks0)
theorem f28 : FOk 28 eRs1 := fRounds rfl ShaN.rs1_eq (by consts dks1 ShaN.ks1)
theorem f29 : FOk 29 eRs2 := fRounds rfl ShaN.rs2_eq (by consts dks2 ShaN.ks2)
theorem f30 : FOk 30 eRs3 := fRounds rfl ShaN.rs3_eq (by consts dks3 ShaN.ks3)
theorem f31 : FOk 31 eRs4 := fRounds rfl ShaN.rs4_eq (by consts dks4 ShaN.ks4)
theorem f32 : FOk 32 eRs5 := fRounds rfl ShaN.rs5_eq (by consts dks5 ShaN.ks5)
theorem f33 : FOk 33 eRs6 := fRounds rfl ShaN.rs6_eq (by consts dks6 ShaN.ks6)
theorem f34 : FOk 34 eRs7 := fRounds rfl ShaN.rs7_eq (by consts dks7 ShaN.ks7)
theorem f35 : FOk 35 eStart := fOk2 rfl fun x y => by body ShaN.start eStart
theorem f36 : FOk 36 eFin := fOk2 rfl fun x y => by body ShaN.fin eFin
theorem f37 : FOk 37 eNrm8 := fOk1 rfl fun x => by body ShaN.nrm8 eNrm8
theorem f38 : FOk 38 eNrm16 := fOk1 rfl fun x => by body ShaN.nrm16 eNrm16
theorem f39 : FOk 39 eDist := fOk2 rfl fun x y => by body ShaN.dist eDist
theorem f40 : FOk 40 eAbsorb := fOk2 rfl fun x y => by body ShaN.absorb eAbsorb

/-- The value of the primitive in the table is stated on words; `ShaN.absorb_eq` is the bridge. -/
theorem f41 : FOk 41 ePrim := by
  have h : opAt shaT (7 + 41) = opSha256Absorb := rfl
  intro xs hl
  rw [h] at hl ⊢
  match xs, hl with
  | x :: y :: List.nil, _ =>
    simp (implicitDefEqProofs := false) only [ePrim, v47, va0, va1, ShaN.absorb_eq]
    rfl

/-- **The value of each definition is that of its term.** -/
theorem shaChain_f : ∀ i < shaEs.length, FOk i (shaEs.getD i (.lit 0)) := by
  intro i hi
  have hi : i < 42 := hi
  match i, hi with
  | 0, _ => exact f0 | 1, _ => exact f1 | 2, _ => exact f2 | 3, _ => exact f3 | 4, _ => exact f4 | 5, _ => exact f5
  | 6, _ => exact f6 | 7, _ => exact f7 | 8, _ => exact f8 | 9, _ => exact f9 | 10, _ => exact f10 | 11, _ => exact f11
  | 12, _ => exact f12 | 13, _ => exact f13 | 14, _ => exact f14 | 15, _ => exact f15 | 16, _ => exact f16 | 17, _ => exact f17
  | 18, _ => exact f18 | 19, _ => exact f19 | 20, _ => exact f20 | 21, _ => exact f21 | 22, _ => exact f22 | 23, _ => exact f23
  | 24, _ => exact f24 | 25, _ => exact f25 | 26, _ => exact f26 | 27, _ => exact f27 | 28, _ => exact f28 | 29, _ => exact f29
  | 30, _ => exact f30 | 31, _ => exact f31 | 32, _ => exact f32 | 33, _ => exact f33 | 34, _ => exact f34 | 35, _ => exact f35
  | 36, _ => exact f36 | 37, _ => exact f37 | 38, _ => exact f38 | 39, _ => exact f39 | 40, _ => exact f40 | 41, _ => exact f41
  | n + 42, h => omega

/-! ## The equation of the primitive -/

/-- **The check of the equation of the block step in an environment.** -/
def shaEqB {ζ : Metalean.Sigs} (k : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  chainB k E hE B shaT 7 shaEs

/-- **The equation of the block step**, from its check and the equations of the seven operations on `Nat`. -/
theorem shaEq_of {ζ : Metalean.Sigs} {k : Nat} {E : Metalean.Env ζ} {hE : EnvWF E} {B : Binds ζ} (h : shaEqB k E hE B = true)
    (hb : ∀ op ∈ baseOps, OpEqAt E B op.name op) : OpEqAt E B opSha256Absorb.name opSha256Absorb := by
  refine opEqAt_chain h shaChain_ok shaChain_f (fun i hi => ?_) 48 (by decide)
  have e : opAt shaT i ∈ baseOps := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [opAt, shaT, baseOps]
    | n + 7, h => omega
  exact hb _ e

end Middle.Prim.Chain.Sha
