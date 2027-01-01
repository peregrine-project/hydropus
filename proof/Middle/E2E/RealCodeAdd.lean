import Middle.E2E.RealCodeAddProg

/-!
# `add 2`, from the assembly model to runs of the emitted code

The program of `Asm/AddTwo.lean`: the eraser gives `(L2, T2)` for the Lean term `add 2`, and `T2` computes a realizer of
`F2 : Fin 2 → Fin 4`, `x ↦ x + 2` (`comp_T2`). Here `realizable_code_data` is applied to it, and no premise is left.

* `finData`, `finData_exact`: `Fin k` with numerals as realizers is first-order data.
* `finData_separates`: a word represents the value of at most one element of `Fin k`.
* `add2_code`: the end theorem at this program.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB
open NaturalModel.Asm NaturalModel.SetModel
open AsmF.AddTwo
open EraseProof.Test.NVL (iidN)
open Veir (MemoryState RuntimeValue)
open PureVeir.Compiler (sym mangle nameStr)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF PapBudget Extends)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

namespace RealCode.Add

attribute [local instance] cntStart cntMode

/-! ## The data -/

/-- **`Fin k` is first-order data**, for `k ≤ 5`: `x` is the constructor tree of the numeral. -/
noncomputable def finData {k : Nat} (hk : k ≤ 5) : FoData ρ2 out2 (natC k) where
  val x := LcnfProof.PassB5.InstanceSrc.natEV (sfinEquiv k x).val
  img x := natW (sfinEquiv k x).val
  fo _ := LcnfProof.PassB5.InstanceSrc.natEV_fo _
  real _ := rfl
  final x := natL_final (Nat.lt_of_lt_of_le (sfinEquiv k x).isLt hk)
  rep x := W_natW_lt ⟨_, Nat.lt_of_lt_of_le (sfinEquiv k x).isLt hk⟩

theorem finData_exact {k : Nat} (hk : k ≤ 5) : (finData hk).Exact := fun _ _ h => h.1

/-- The λpure value of a number. -/
def num (n : Nat) : PureVeir.Impure.IVal := E2E.toPV (natW n)

theorem enc_fn (x : AEl (natC 2)) : (finData (k := 4) (by decide)).enc (fn F2 x) = num ((sfinEquiv 2 x).val + 2) :=
  congrArg num (F2_apply x)

/-! ## The words of the data -/

theorem num_zero : num 0 = .ctor (ctorInfo iidN 0 0) List.nil List.nil := E2E.toPV_ctor _ _ _

theorem num_succ (n : Nat) : num (n + 1) = .ctor (ctorInfo iidN 1 1) (List.cons (num n) List.nil) List.nil := E2E.toPV_ctor _ _ _

/-- A word of the memory represents at most one numeral. -/
theorem num_robj_inj {R : PureVeir.Proof.RtCtx} [PureVeir.Proof.NoKinds R] {m : MemoryState} :
    ∀ {n k p : Nat}, PureVeir.Proof.RObj R m (num n) p → PureVeir.Proof.RObj R m (num k) p → n = k := by
  intro n
  induction n with
  | zero =>
    intro k p h1 h2
    cases k with
    | zero => rfl
    | succ k =>
      rw [num_zero, PureVeir.Proof.RObj_ctorN] at h1
      rw [num_succ, PureVeir.Proof.RObj_ctorN] at h2
      simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord] at h1 h2
      omega
  | succ n ih =>
    intro k p h1 h2
    cases k with
    | zero =>
      rw [num_succ, PureVeir.Proof.RObj_ctorN] at h1
      rw [num_zero, PureVeir.Proof.RObj_ctorN] at h2
      simp [ctorInfo, PureVeir.Proof.HeaderAt, PureVeir.Compiler.ctorHasFields, PureVeir.Compiler.boxWord] at h1 h2
      omega
    | succ k =>
      rw [num_succ, PureVeir.Proof.RObj_ctorN] at h1 h2
      simp [ctorInfo, PureVeir.Proof.RFields.eq_1, PureVeir.Proof.RFields.eq_2] at h1 h2
      obtain ⟨-, -, ⟨q, hq, ho⟩, -⟩ := h1
      obtain ⟨-, -, ⟨q', hq', ho'⟩, -⟩ := h2
      obtain rfl := hq.unique hq'
      rw [ih ho ho']

/-- **`finData` separates the values**: a word represents the value of at most one element. -/
theorem finData_separates [LiveB] {k : Nat} (hk : k ≤ 5) {ds : List (Decl .impure)} {Cs : List Name}
    {w : CW} {p : Nat} (x y : AEl (natC k)) (hx : CVal ds Cs w ((finData hk).enc x) p) (hy : CVal ds Cs w ((finData hk).enc y) p) :
    x = y := by
  have h : (sfinEquiv k x).val = (sfinEquiv k y).val := num_robj_inj hx.2.2 hy.2.2
  exact (sfinEquiv k).injective (Fin.ext h)

/-! ## The end theorem at this program -/

/-- **`add 2`, from the assembly model to the emitted code, with no premise.** There is a closure `g` that maps the numeral `x` to `x + 2`,
    for `x < 2`. Each run of the emitted `main` that succeeds, from a world with the stated room (`w.b`), returns a reference to `g`, and each run
    that succeeds of an application of it, by a client, to the numeral `x`, from a world with the stated room, returns a reference to the numeral
    `x + 2`. -/
theorem add2_code [LiveB] (F fi fuel n : Nat) :
    letI := rtE F
    let K := knotRC TE fi (fueled fuel (tableC addDs Cs List.nil)) n
    ∃ g, (pureRun (progC addDs) mainName).Res g ∧
      (∀ x : AEl (natC 2), (pureStr (progC addDs)).app g (num (sfinEquiv 2 x).val) (num ((sfinEquiv 2 x).val + 2))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC addDs) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal addDs Cs w' g p) ∧
      ∀ (x : AEl (natC 2)) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal addDs Cs w g c → CVal addDs Cs w (num (sfinEquiv 2 x).val) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC addDs) (costF (progC addDs)) g (num (sfinEquiv 2 x).val) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal addDs Cs w' (num ((sfinEquiv 2 x).val + 2)) p := by
  letI := rtE F
  have h := realizable_code_data (ρ := ρ2) ⟨rfl, rfl⟩ side2.1 side2.2.1 side2.2.2.1 side2.2.2.2.1 out2_eq side2.2.2.2.2 comp_T2
    (finData (by decide)) (fun _ => finData (k := 4) (by decide)) (fun _ => finData_exact _) (linked F) fi fuel n
  simp only [enc_fn, decls_eq] at h
  exact h

end RealCode.Add
