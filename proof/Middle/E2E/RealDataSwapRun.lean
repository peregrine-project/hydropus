import Middle.E2E.RealDataRuns
import Middle.E2E.RealDataRev

/-!
# A run of the emitted code of `swapN` at a pair returns: the table, `main`, the client, and the first part of the application

The declarations, their table and the runs are evaluated inside Lean with a proof (`EvalSteps.lean`). Each `steps_def` goes on where the last one
stopped. The theorem is in `RealDataSwapReturns.lean`.
-/

set_option autoImplicit false

namespace KleeneReal.DataRev
open LcnfProof.PassB PureVeir.WeakForm PureVeir.WeakForm.Example
open PureVeir.Proof.RcMain (tableC fueled)
open PureVeir.Compiler (sym mangle nameStr)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def swDs := declsOf sw_out.1 sw_out.2
steps_def swCs := closuresOf swDs
steps_def swT0 := tableC swDs swCs .nil
steps_def swT1 := swT0
steps_def swT := swT1

/-- The interpreter on the emitted functions. -/
noncomputable abbrev swK := runC TE 11 (fueled 4 swT) failC 3 7

steps_def swM0 := startC (swT.map (·.1)) (2 ^ 32)
steps_def swR1 := swK (sym (mangle (nameStr mainName))) #[] swM0
steps_def swM1 := memD swR1

/-- The client: two closures for the slots of the types, the words `1` of `0` and `3` of `true`, and the object of the pair. -/
noncomputable def swArg : Bld :=
  ctorT (ctorInfo ⟨⟨.MPfile .nil, "Prod"⟩, 0⟩ 0 4) (consL (papT swDs boxName) (consL (papT swDs boxName) (consL (boxB 1) (consL (boxB 3) nilL))))
theorem swArg_eq : DTy.bld swDs (idOf sw_P) (.prod .nat .bool) (0, true) = swArg := by krfl

steps_def swB := swArg swM1
steps_def swM2 := memD swB
theorem swB_ok : swB = .ok (swM2, 66032) := rfl

end KleeneReal.DataRev
