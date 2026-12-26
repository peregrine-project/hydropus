import LcnfProof.PassB5.Guarded0
import LcnfProof.LBEnv.BackApp

/-!
# Application of realizers under the relaxed fixpoint condition

`G0.back_app_guarded`: the statement of `back_app_guarded` (`LBEnv/BackApp.lean`) for the copy
`G0` of the guarded simulation (`PassB5/Guarded0.lean`), whose condition `G0.wfix`/`G0.LenvWfix`
admits fixpoint definitions with `principalArgIdx = 0` and any body, which every output of the
eraser meets (`eraseEntry_wfixOut`). The proof is that of `back_app_guarded`, with `G0.simG`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv.G0

/-- `back_app` for the guarded semantics under `G0.LenvWfix`: when a represented closed λ□ value
`f` applied to a represented value `x` evaluates (guarded) to `v`, the representing λ□env values
apply (`ApplyV`) to a value representing `v`. -/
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

end LcnfProof.LBEnv.G0
