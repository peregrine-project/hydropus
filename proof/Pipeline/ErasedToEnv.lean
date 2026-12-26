import Pipeline.Composite
import LcnfProof.PassB5.Compose

/-!
# The field `LBoxSemGaps.erasedToEnv`

`erasedToEnv` proves `IRSem.LBox.ErasedToEnv` (the step from `Ref = LBEval defaultFlags` to λ□env
on the eraser's output) from the bridge `lbeval_to_evalEnv` (`PassB5/Bridge.lean`), whose side
conditions are closedness of the main term and of the bodies, and the relaxed fixpoint condition `WfixOut`
(`G0.wfix` of the main term and of every body; `eraseEntry_wfixOut`, `PassB5/Compose.lean`).

`lean_pure_correct_fo_nogaps` is `lean_pure_correct_fo_gaps` (`Pipeline/Composite.lean`) with
neither the hypothesis `ErasedToEnv` nor `inputCheck`.
`lboxSemGaps_of` reduces `LBoxSemGaps` to its other field, `GuardedToUnguarded`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv
open Metalean (Defeq)

namespace Pipeline

open LcnfProof.PassB LcnfProof.Impure IRSem.LBox LcnfProof.PassB5

/-- **`LBoxSemGaps.erasedToEnv`**, proved: the bridge `lbeval_to_evalEnv` with its side conditions discharged on
the eraser's output. -/
theorem erasedToEnv : ErasedToEnv := by
  intro P decls ζ E B view cfg lps e t lenv tb inl w henv hwf hview hpre he hty hfrag hrun hw hfo
  obtain ⟨lenv2, tb2, hp2, hc, hcl, -⟩ :=
    eraseEntry_inputCheck henv hwf hview hpre he hty hfrag hrun
  obtain ⟨lenv3, tb3, hp3, hwo⟩ := eraseEntry_wfixOut henv hwf hview hpre he hty hfrag hrun
  cases hp2
  cases hp3
  obtain ⟨v, d, hv, hr, -⟩ := lbeval_to_evalEnv hw hc hcl hwo hfo
  exact ⟨v, d, hv, hr⟩

/-- `LBoxSemGaps` reduces to the hypothesis `GuardedToUnguarded`. -/
theorem lboxSemGaps_of (h : GuardedToUnguarded) : LBoxSemGaps :=
  ⟨h, erasedToEnv⟩

/-- **Lean to λpure, first-order results, no open hypothesis**: the hypotheses of
`erase_correct_firstorder` and the success of pass B on the emitted program. -/
theorem lean_pure_correct_fo_nogaps {P decls : List ConstantInfo}
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {lps : List Name} {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} {out : PassBOut}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hout : passBOut lenv tb = .ok out) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∃ rv, FOVal rv ∧ rbE rv = foErase (evalEnvOf view cfg P) v [] ∧ PassBRel lenv rv w := by
  obtain ⟨lenv2, tb2, hp2, -, -, hin⟩ :=
    eraseEntry_inputCheck henv hwf hview hpre he hty hfrag hrun
  cases hp2
  exact lean_pure_correct_fo_gaps erasedToEnv henv hwf hview hpre he hty hfrag hrun hev hfo hout
    hin

end Pipeline
