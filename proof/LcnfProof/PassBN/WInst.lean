import LcnfProof.PassBN.WTy

/-!
# Pass B: a third instance of the corrected invariant

`(LC, TC)` (`Asm/Nat/CaseRun.lean`, compiled in `Instance.lean`: `Nat.casesOn (2 ^ 100 + 1) 7
(fun m => Nat.add m 2)` as the eraser emits it: a `let`, a `case` on a saturated `Nat.beq` (the
`UInt8` scrutinee of `boolConv`), a lifted `λ` applied by a closure call) satisfies `WfLBE3`, and
pass B's output satisfies `WfPure` and the conclusion of `B_chk_decls_statement` (kernel runs).

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

theorem wfLBE3_C : WfLBE3 (AsmNat.NonVacuity.LC, AsmNat.NonVacuity.TC) :=
  ⟨⟨⟨wfLB_of_checks (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, by decide +kernel⟩

theorem frag_C : PureVeir.Proof.InFragment
    (rtOfP (wrapDs Instance.outC.decls) (EmitRelN.widthsN Instance.outC.decls))
    (IProg.ofDeclsP (wrapDs Instance.outC.decls)) (wrapDs Instance.outC.decls) = true := by
  decide +kernel

/-- `WfPure` of pass B's output from `WfLBE3` and `InFragment` of that output (the other five
conjuncts proved for every program). -/
theorem wfPure_of_frag {p : LProg} {out : PassBOut} (hp : WfLBE3 p) (ho : passBOut p.1 p.2 = .ok out)
    (hf : PureVeir.Proof.InFragment (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls))
      (IProg.ofDeclsP (wrapDs out.decls)) (wrapDs out.decls) = true) : WfPure out.decls :=
  ⟨wcheck_of_wfLBE hp.toWfLBE2.toWfLBE ho, hf, srcProgB_passBOut ho,
    namesP2_passBOut hp.toWfLBE2.toWfLBE.ops hp.toWfLBE2.toWfLBE.wf.input ho,
    arB_of_wfLBE2 hp.toWfLBE2 ho, sigBP_passBOut ho⟩

/-- **The third instance**: `WfLBE3 (LC, TC)`, `WfPure` of pass B's output, and the conclusion
of `B_chk_decls_statement` on it. -/
theorem B_wf_corrected3_instance_C :
    WfLBE3 (AsmNat.NonVacuity.LC, AsmNat.NonVacuity.TC) ∧ WfPure Instance.outC.decls ∧
      ∀ f ps b, mkDecl f ps b ∈ Instance.outC.decls.toList.map E2E.NatW.wrapDecl →
        chk (rtOfP (wrapDs Instance.outC.decls) (EmitRelN.widthsN Instance.outC.decls))
          (IProg.ofDeclsP (wrapDs Instance.outC.decls)) none (jpCtx b) .obj
          (declCtx (mkDecl f ps b) (ps.map fun _ => RTy.obj) b) b = true :=
  ⟨wfLBE3_C, wfPure_of_frag wfLBE3_C Instance.passBOutC frag_C,
    fun f ps b h => chk_of_frag wfLBE3_C.self Instance.passBOutC frag_C f ps b
      (List.mem_append_left _ h)⟩

end LcnfProof.PassB.N.WfB
