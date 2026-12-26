import LcnfProof.LBEnv.Guarded

/-!
# Pass A and application of realizers

The adequacy lemma `back_app` of the design note (§3.6), for pass A: when a closed λ□ value `f`
applied to a value `x` evaluates to `v`, the λ□env values representing `f` and `x` apply
(`ApplyV`) to a value representing `v`. This is the clause of an application in the composition
`VRel` with the assembly model, whose realizers are closed λ□ values applied with `app`.

Both are the companion statements of the simulations (`AStmt`, `SG`) with the head the variable
`0` of the environment `[wf]`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

theorem EvalEnv.inv_bvar {lenv : GlobalDeclarations} {ρ : List EVal} {i : Nat} {v : EVal}
    (h : EvalEnv lenv ρ (.bvar i) v) : ρ[i]? = some v := by
  cases h with
  | bvar e => exact e

/-- `back_app` for the unguarded semantics. -/
theorem back_app {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) {wf wx : EVal}
    {f x v : LBTerm} (hf : Repr wf f) (hx : Repr wx x)
    (h : LBEval unguardedFlags lenv (.app f x) v) :
    ∃ rv, ApplyV lenv wf wx rv ∧ Repr rv v := by
  have hfc : AllClosed [f] := fun t ht => by rw [List.mem_singleton.mp ht]; exact hf.closed
  obtain ⟨vf, rv, d, ap, r⟩ := (sim hcl h).2 [wf] [f] (.bvar 0) wx x (.cons hf .nil) rfl hx
    (by rw [substl_bvar [f] 0 f hfc rfl])
  have e := d.inv_bvar
  simp only [List.getElem?_cons_zero, Option.some.injEq] at e
  subst e
  exact ⟨rv, ap, r⟩

/-- `back_app` for the guarded semantics of the erasure theorems. -/
theorem back_app_guarded {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : LenvWfix lenv) {wf wx : EVal} {f x v : LBTerm} (hf : ReprG wf f) (hx : ReprG wx x)
    (h : LBEval defaultFlags lenv (.app f x) v) :
    ∃ rv, ApplyV lenv wf wx rv ∧ ReprG rv v := by
  have hfc : AllClosed [f] := fun t ht => by rw [List.mem_singleton.mp ht]; exact hf.closed
  obtain ⟨vf, rv, d, ch, r⟩ := (simG hcl hwl h).2 [wf] [f] (.bvar 0) [wx] [x] (.cons hf .nil) rfl
    rfl (.cons hx .nil) (by simp) (by rw [substl_bvar [f] 0 f hfc rfl]; rfl)
  have e := d.inv_bvar
  simp only [List.getElem?_cons_zero, Option.some.injEq] at e
  subst e
  cases ch with
  | cons ap ch' =>
    cases ch'
    exact ⟨rv, ap, r⟩

end LcnfProof.LBEnv
