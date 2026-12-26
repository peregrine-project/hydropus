import EraseProof.Machine.Cases
import EraseProof.Simulation.Ind
import EraseProof.Machine.CasesNat
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases

/-!
# Erasure of the results of the kernel operations

A kernel operation on `Nat` returns a number, a `Bool` or a `Decidable` value. `erasesM_res`: the
source value of the result erases to the λ□ form of the result, which is the encoding `enc x` when
the value is the literal `x`. `erasesM_decV` is the part for the `Decidable` value of a comparison.

Counterpart: the `eval_prim` case of MetaRocq's `erases_correct` (primitive integers,
`erasure/theories/ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **The value of a comparison erases to `Decidable.intro □ b □`.** -/
theorem erasesM_decV (H : MachineEnv E B lps σ lenv) {c : Name} {o : DecOp} {x y : Nat} {b : Bool}
    (ho : decOp? c = some o) (hd : decDeclB σ o = true)
    (hb : ErasesMR E B lps σ .nil List.nil (boolE b) (boolT b)) :
    ErasesMR E B lps σ .nil List.nil (decV c x y b) (decT b) := by
  obtain ⟨-, -, ⟨cv, hcv, hi, h0, hp, hf⟩, -, -⟩ := decDeclB_spec hd
  have h := ErasesMR.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
    (us := List.nil)
    (as := [decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)), boolE b,
      decPf c (.lit (.natVal x)) (.lit (.natVal y))])
    (as' := [.box, boolT b, .box]) hcv (by rw [hi]; decide) (hi ▸ H.dec.np c o ho hd)
    (hi ▸ decDeclB_indId hd) (by simp [hp, hf]) rfl (fun i a a' ha ha' => by
      match i with
      | 0 => cases ha; cases ha'; exact .box (H.dec.prop x y ho hd)
      | 1 => cases ha; cases ha'; exact hb
      | 2 => cases ha; cases ha'; exact .box (H.dec.pf x y ho hd)
      | i + 3 => simp at ha)
  rw [h0] at h
  exact h

/-- The source value of a table operation's result erases to the result's λ□ form, which is the
encoding when the value is a literal. -/
theorem erasesM_res (H : MachineEnv E B lps σ lenv) (hB : BoolDecl σ) {c : Name} {us : List Level}
    {xs : List Nat} {r : NatRes} {v : Lean.Expr} (hres : resExprA σ c us xs r = some v) :
    ErasesMR E B lps σ .nil List.nil v r.toLB ∧ ∀ x, v = .lit (.natVal x) → r.toLB = enc x := by
  cases r with
  | nat m =>
    cases hres
    refine ⟨.litVal, fun x hx => ?_⟩
    cases hx; rfl
  | bool b =>
    refine ⟨erasesM_res_bool hB H.boolNP b hres, fun x hx => ?_⟩
    subst hx
    cases b <;> simp [resExprA, resExpr] at hres
  | dec b =>
    rcases resExprA_cases hres with h | ⟨b', o, x, y, hr, ho, rfl, rfl, hd, rfl⟩
    · cases h
    · cases hr
      exact ⟨erasesM_decV H ho hd (erasesM_res_bool hB H.boolNP b rfl), fun z hz => by
        have h : Lean.Expr.const ``Decidable.intro List.nil = .lit (.natVal z) :=
          congrArg Lean.Expr.getAppFn hz
        cases h⟩







end EraseProof.MachineMR
