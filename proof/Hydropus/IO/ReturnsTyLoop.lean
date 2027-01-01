import Hydropus.IO.ReturnsTySrc

/-!
# The cost of a loop over a number

`loopDs k` is the λpure program of the loop that starts at 0 and adds `k` in each of `n` steps. **`loop_cost`**: it takes `11 * n + 11` references and 48
bytes while its numbers are below `2^63`. **`two_bound`**: so the module of `twoN` returns, and no cost is left to compute.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open LcnfProof.PassB (mainName)

namespace Hydropus.IO.Data

/-- The program: the call of the loop at 0, `main`, and the loop. -/
def loopN : Name := .str (.str (.str (lam 4) "_spec") "_sp0") "_dp"
def callD : Decl .impure := D 0 (lam 0) #[0] <| L 0 1 (.lit (.nat 0)) <| L 0 2 (.fap loopN #[A 1, A 0]) <| .return (V 2)
def loopD (k : ℕ) : Decl .impure := D 4 loopN #[0, 1] <| L 4 2 (.lit (.nat 0)) <| L 4 3 (t := ImpureType.uint8) (.fap ``Nat.beq #[A 1, A 2]) <|
  onBool 3 (L 4 4 (.lit (.nat 1)) <| L 4 5 (.fap ``Nat.sub #[A 1, A 4]) <| L 4 6 (.fap loopN #[A 0, A 5]) <| L 4 7 (.lit (.nat k)) <|
    L 4 8 (.fap ``Nat.add #[A 6, A 7]) <| .return (V 8)) <| .return (V 0)
def loopDs (k : ℕ) : List (Decl .impure) := .cons callD (.cons (mainD 3 (lam 0)) (.cons (loopD k) .nil))

theorem loop_decls (k : ℕ) : (progC (loopDs k)).decl? loopN = some (loopD k) ∧ (progC (loopDs k)).decl? (lam 0) = some callD ∧
    (progC (loopDs k)).decl? mainName = some (mainD 3 (lam 0)) := ⟨rfl, rfl, rfl⟩

/-- The bytes of a builtin on two numbers. -/
theorem bytes_prim {ds : List (Decl .impure)} {f : Name} (hn : (progC ds).decl? f = none) (hf : natCall? f = none) (n a b : ℕ) :
    bytesCall noX (progC ds) (n + 1) f (.cons (.num a) (.cons (.num b) .nil)) = RcRet.primNB f a b := by
  simp [bytesCall, hn, noX, RcRet.primB_two hf]

/-- **The calls of the loop**: 11 references for each step, and no bytes while the numbers are words. -/
theorem loop_call {k : ℕ} (hk : k < 2 ^ 63) (n : ℕ) (h1 : n < 2 ^ 63) (h2 : k * n < 2 ^ 63) :
    callDeclS (progC (loopDs k)) (8 * n + 8) loopN (.cons (.num 0) (.cons (.num n) .nil)) = .ok (.num (k * n), 11 * n + 3) ∧
      bytesCall noX (progC (loopDs k)) (8 * n + 8) loopN (.cons (.num 0) (.cons (.num n) .nil)) = 0 := by
  have pb := prim_beq (ds := loopDs k) rfl
  have ps := prim_sub (ds := loopDs k) rfl
  have pa := prim_add (ds := loopDs k) rfl
  have b := fun f h1 h2 => bytes_prim (ds := loopDs k) (f := f) h1 h2
  induction n with
  | zero =>
    constructor
    · rw [callDeclS]; run [(loop_decls k).1, loopD, pb _ _ _]
    · rw [bytesCall]
      run [(loop_decls k).1, loopD, bytesCode, bytesLet, noX, altForTag, evalLet, RcRet.primNB, callDeclS_sound (pb _ _ _), b ``Nat.beq rfl rfl]
  | succ n ih =>
    rw [Nat.mul_succ k] at h2 ⊢
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
    rw [show 8 * (n + 1) + 8 = 8 * n + 8 + 7 + 1 by omega]
    constructor
    · rw [callDeclS]; run [(loop_decls k).1, loopD, pb _ _ _, ps _ _ _, pa _ _ _, i1]; omega
    · rw [bytesCall]
      run [(loop_decls k).1, loopD, bytesCode, bytesLet, noX, altForTag, evalLet, RcRet.primNB, callDeclS_sound (pb _ _ _), callDeclS_sound (ps _ _ _),
        callDeclS_sound (pa _ _ _), callDeclS_sound i1, i2, b ``Nat.beq rfl rfl, b ``Nat.sub rfl rfl, b ``Nat.add rfl rfl]
      exact ⟨by omega, by rw [ite_eq_left ⟨by omega, hk⟩, ite_eq_left (by omega)]⟩

/-- **The cost of the loop at `n`**: `11 * n + 11` references, and 48 bytes, those of the closure of `main` and of the frame of its call. By `CostObs.det`
it is the only cost. -/
theorem loop_cost {k n : ℕ} (hk : k < 2 ^ 63) (hn : n < 2 ^ 63) (hm : k * n < 2 ^ 63) :
    CostObs (progC (loopDs k)) (.app .main (.num n)) (.num (k * n)) (11 * n + 11) 48 := by
  obtain ⟨i1, i2⟩ := loop_call hk n hn hm
  obtain ⟨-, d1, d2⟩ := loop_decls k
  have h1 : callDeclS (progC (loopDs k)) (8 * n + 12) (lam 0) (.cons (.num n) .nil) = .ok (.num (k * n), 11 * n + 6) := by
    rw [callDeclS]; run [d1, callD, i1]; omega
  have h2 : bytesCall noX (progC (loopDs k)) (8 * n + 12) (lam 0) (.cons (.num n) .nil) = 0 := by
    rw [bytesCall]; run [d1, callD, bytesCode, bytesLet, noX, evalLet, callDeclS_sound i1, i2]
  have h3 : applyValS (progC (loopDs k)) (8 * n + 13) (.pap (lam 0) .nil) (.cons (.num n) .nil) = .ok (.num (k * n), 11 * n + 6) := by
    run [applyValS, d1, callD, h1]
  have h4 : callDeclS (progC (loopDs k)) 3 mainName .nil = .ok (.pap (lam 0) .nil, 1) := by rw [callDeclS]; run [d2, d1, mainD, callD]
  have h5 : bytesCall noX (progC (loopDs k)) 3 mainName .nil = 32 := by
    rw [bytesCall]; run [d2, d1, mainD, callD, bytesCode, bytesLet, noX, evalLet, closB, RcRet.cell]
  have h6 : bytesApply noX (progC (loopDs k)) (8 * n + 13) (.pap (lam 0) .nil) (.cons (.num n) .nil) = 16 := by
    run [bytesApply, d1, callD, stepsB, frameB, RcRet.cell, h2, callDeclS_sound h1]
  have h := CostObs.app (.main h4) .num h3
  rwa [h5, h6, show 1 + 1 + 1 + (11 * n + 6) + 2 = 11 * n + 11 by omega] at h

theorem twoN_eq : ∀ n, twoN n = 2 * n
  | 0 => rfl
  | n + 1 => congrArg (· + 2) (twoN_eq n)

/-- **The module of `twoN` returns `twoN n` within `11 * n + 11` references and 48 bytes**, with the state after the run, if these references are fewer than
`2^32` (`n ≤ 390451571`). For a larger `n` the statement `CallAt` has no content, since it asks for this bound itself; so the bound is a premise here.
`hs` says what the λpure program is after the passes. -/
theorem two_bound.{u} {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output} {f : ℕ}
    (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt f c two.model twoU .nat .nat rfl rfl)
    (hp : kernelPure c.route.box twoU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) (hs : srcOf (c.route.dsBig ds) = loopDs 2) :
    ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
      ∀ n : ℕ, 11 * n + 11 < 2 ^ 32 → CallAt (a := .nat) (b := .nat) c.route o.pure q runAt ids n (twoN n) (11 * n + 11) 48 := by
  obtain ⟨C, q, hq, ht, H⟩ := (two_src hm hi hcl hp ho hb hc).state ho hb hc
  obtain ⟨rfl, -⟩ := emit_big ho hb
  refine ⟨C, q, hq, ht, fun n hn => ?_⟩
  obtain ⟨w, hw, -, h⟩ := H n trivial
  cases (show w = .num (twoN n) from hw)
  exact h _ _ (funCost_num.2 (hs ▸ twoN_eq n ▸ loop_cost (by decide) (by omega) (by omega)))

end Hydropus.IO.Data
