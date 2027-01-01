import LcnfProof.PassB5.Guarded0
import EraseProof.FirstOrder

/-!
# From the substitution semantics of the erasure theorems to λ□env

`erase_correct_firstorder` concludes `LBEval defaultFlags lenv tb (foErase σ v [])`; pass B's
theorems (such as `passB_correct_fo`) take an environment derivation
`EvalEnv lenv [] tb v` with a first-order `v` (`FOVal`). `lbeval_to_evalEnv` relates the two.

Flags. `defaultFlags` has `with_guarded_fix := true`: a fixpoint unfolds only applied to
`principalArgIdx + 1` arguments (rule `fix`) and is a value with fewer (rule `fixValue`);
`with_constructor_as_block := false`. `lbox_env_correct_guarded` (`LBEnv/Guarded.lean`) covers
`defaultFlags` when every fixpoint definition of the main term and of every constant body begins with at least
`principalArgIdx + 1` λs. The eraser does not meet that condition in general: it
emits `principalArgIdx = 0` for compiled pre-definitions, and their body is the erasure of a λ,
which the erasure relation on declarations allows to be `□`. This bridge uses the guarded
simulation under the relaxed condition `G0.wfix`, which asks a
definition with `principalArgIdx = r` for `r = 0` or at least `r + 1` λs: a definition with
`principalArgIdx = 0` unfolds on its first argument in `LBEval defaultFlags`, as in λ□env, so its
body need not be a λ. The fixpoints of recursors (`recFix`) have `principalArgIdx` the number of
the motive's binders minus one and that many λs plus one. `WfixOut` (`G0.wfix` of the main term,
`G0.LenvWfix` of the environment) holds for every output of the eraser (`eraseEntry_wfixOut`,
`PassB5/Compose.lean`, from the `wfix` condition on erasures and the traversal's final state
invariant, `PassB5/EraseState.lean`); `wfixOutB` decides it.

The other side conditions of the guarded simulation are `closedn 0 tb` and `BodiesClosedL lenv`.
The result `foErase σ v []` is always a first-order λ□ term (`foErase_foTerm`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB5

open LcnfProof.LBEnv

/-- A property of `□` and of constructor trees holds of the structural erasure of any expression. -/
theorem foErase_ind {P : LBTerm → Prop} (hbox : P .box)
    (hctor : ∀ {ind : InductiveId} {c : Nat} {args : List LBTerm}, (∀ a ∈ args, P a) → P (mkApps (.construct ind c []) args)) (σ : EvalEnv) :
    ∀ (e : Expr) (acc : List LBTerm), (∀ a ∈ acc, P a) → P (foErase σ e acc) := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro acc h
    rw [foErase]
    apply ihf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha [] (by simp)
    · exact h x hx
  | const c us =>
    intro acc h
    rw [foErase]
    split
    · split
      · exact hbox
      · split
        · exact hctor h
        · exact hbox
    · exact hbox
  | _ => intro acc _; rw [foErase] <;> first | exact hbox | (intros; contradiction)

/-- The structural erasure of any expression is a first-order λ□ term (constructor trees with `□`
leaves). -/
theorem foErase_foTerm (σ : EvalEnv) :
    ∀ (e : Expr) (acc : List LBTerm), (∀ a ∈ acc, FOTerm a) → FOTerm (foErase σ e acc) :=
  foErase_ind .box .ctor σ

/-- The condition of the guarded simulation on the λ□ program: every fixpoint definition of the
main term and of every constant body has `principalArgIdx = 0` or begins with at least
`principalArgIdx + 1` λs. -/
structure WfixOut (lenv : GlobalDeclarations) (tb : LBTerm) : Prop where
  main : G0.wfix tb = true
  env : G0.LenvWfix lenv

/-- `WfixOut`, decided. -/
def wfixOutB (lenv : GlobalDeclarations) (tb : LBTerm) : Bool := G0.lenvWfixB lenv && G0.wfix tb

theorem WfixOut.of_B {lenv : GlobalDeclarations} {tb : LBTerm} (h : wfixOutB lenv tb = true) :
    WfixOut lenv tb := by
  simp only [wfixOutB, Bool.and_eq_true] at h
  exact ⟨h.2, G0.lenvWfix_of_B h.1⟩

/-- **The semantics bridge.** A closed λ□ term, in an environment with closed bodies and under
`WfixOut`, that evaluates in `LBEval defaultFlags` (the semantics of `erase_correct`) to a
first-order term `w` evaluates in λ□env from the empty environment to a first-order value `v`
(`FOVal`, the hypothesis of `passB_correct_fo'`) whose read-back is `w`; `v` is the only value
that represents `w`. -/
theorem lbeval_to_evalEnv {lenv : GlobalDeclarations} {tb w : LBTerm}
    (h : LBEval defaultFlags lenv tb w) (hc : closedn 0 tb = true) (hcl : BodiesClosedL lenv)
    (hwf : WfixOut lenv tb) (hw : FOTerm w) :
    ∃ v, EvalEnv lenv [] tb v ∧ FOVal v ∧ rbE v = w ∧ ∀ v', Repr v' w → v' = v :=
  G0.lbox_env_correct_guarded_fo hcl hwf.env h hc hwf.main hw

/-- The bridge at the conclusion of `erase_correct_firstorder`. -/
theorem lbeval_to_evalEnv_foErase {lenv : GlobalDeclarations} {tb : LBTerm} {σ : EvalEnv}
    {e : Expr} (h : LBEval defaultFlags lenv tb (foErase σ e [])) (hc : closedn 0 tb = true)
    (hcl : BodiesClosedL lenv) (hwf : WfixOut lenv tb) :
    ∃ v, EvalEnv lenv [] tb v ∧ FOVal v ∧ rbE v = foErase σ e [] :=
  let ⟨v, d, hv, hr, _⟩ :=
    lbeval_to_evalEnv h hc hcl hwf (foErase_foTerm σ e [] (by simp))
  ⟨v, d, hv, hr⟩

end LcnfProof.PassB5
