import LcnfProof.PassBN.WSig

/-!
# The corrected invariant of pass B reduced to four conjuncts

`WfPure` has six conjuncts. Two hold for pass B's output under `WfLBE`: `wcheck`
(`wcheck_of_wfLBE`, `WCheck.lean`) and `sigBP` (`sigBP_passBOut`, `WSig.lean`, for every program
pass B compiles). `B_wf_rest_statement` is the remainder: the emitter's fragment (`InFragment`),
its source check (`srcProgB`), the names (`namesP2`) and the parameter counts (`arB`) of the
translated declarations. `B_wf_corrected_of_rest`: the remainder gives the corrected invariant;
`passBPassR` is pass B as a `PassI` with `pre := WfLBE`, `post := WfPure` from the remainder.

Counterpart: CertiRocq's `Post` of the λ□ → λANF translation (`LambdaANF/toplevel_theorems.v`).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-- The open part of the corrected invariant: the four conjuncts of `WfPure` other than `wcheck`
and `sigBP`. -/
def B_wf_rest_statement : Prop :=
  ∀ (p : LProg) (out : PassBOut), WfLBE p → passBOut p.1 p.2 = .ok out →
    PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
        (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true ∧
      srcProgB (wrapDs out.decls) = true ∧ namesP2 (wrapDs out.decls) = true ∧
      arB (wrapDs out.decls) = true

/-- **The corrected invariant from its open part.** -/
theorem B_wf_corrected_of_rest (H : B_wf_rest_statement) : B_wf_corrected_statement :=
  fun p out hp ho =>
    let ⟨h1, h2, h3, h4⟩ := H p out hp ho
    ⟨wcheck_of_wfLBE hp ho, h1, h2, h3, h4, sigBP_passBOut ho⟩

/-- Pass B as a pass with invariants, `pre := WfLBE`, `post := WfPure`, from the open part. -/
def passBPassR (H : B_wf_rest_statement) : PassI LBoxN PureN := passBPassE (B_wf_corrected_of_rest H)

/-- The open part holds on `(L1, T1)` and `(LR3, TR3)` (non-vacuity of its hypotheses). -/
theorem B_wf_rest_instances :
    (WfLBE (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) ∧
      (PureVeir.Proof.InFragment (rtOfP (wrapDs Instance.out1.decls) (EmitRelN.widthsN Instance.out1.decls))
        (IProg.ofDeclsP (wrapDs Instance.out1.decls)) (wrapDs Instance.out1.decls) = true ∧
      srcProgB (wrapDs Instance.out1.decls) = true ∧ namesP2 (wrapDs Instance.out1.decls) = true ∧
      arB (wrapDs Instance.out1.decls) = true)) ∧
    (WfLBE (Instance.LR3, Instance.TR3) ∧
      (PureVeir.Proof.InFragment (rtOfP (wrapDs Instance.out3.decls) (EmitRelN.widthsN Instance.out3.decls))
        (IProg.ofDeclsP (wrapDs Instance.out3.decls)) (wrapDs Instance.out3.decls) = true ∧
      srcProgB (wrapDs Instance.out3.decls) = true ∧ namesP2 (wrapDs Instance.out3.decls) = true ∧
      arB (wrapDs Instance.out3.decls) = true)) :=
  ⟨⟨wfLBE_L1, wfPure_out1.frag, wfPure_out1.src, wfPure_out1.names, wfPure_out1.ar⟩,
   ⟨wfLBE_R3, wfPure_out3.frag, wfPure_out3.src, wfPure_out3.names, wfPure_out3.ar⟩⟩

end LcnfProof.PassB.N.WfB
