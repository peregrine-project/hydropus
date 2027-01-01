import Middle.E2E.RealDataRuns
import Middle.E2E.RealDataMap

/-!
# A run of the emitted code of `mapS` at a list returns: the table, `main`, the client, and the first part of the application

The declarations, their table and the runs are evaluated inside Lean with a proof (`EvalSteps.lean`). Each `steps_def` goes on where the last one
stopped. The theorem is in `RealDataMapReturns.lean`.
-/

set_option autoImplicit false

namespace KleeneReal.DataMap
open LcnfProof.PassB PureVeir.WeakForm PureVeir.WeakForm.Example
open PureVeir.Proof.RcMain (tableC fueled)
open PureVeir.Compiler (sym mangle nameStr)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def mpDs := declsOf mp_out.1 mp_out.2
steps_def mpCs := closuresOf mpDs
steps_def mpT0 := tableC mpDs mpCs .nil
steps_def mpT1 := mpT0
steps_def mpT := mpT1

/-- The interpreter on the emitted functions. -/
noncomputable abbrev mpK := runC TE 12 (fueled 6 mpT) failC 3 10

steps_def mpM0 := startC (mpT.map (·.1)) (2 ^ 32)
steps_def mpR1 := mpK (sym (mangle (nameStr mainName))) #[] mpM0
steps_def mpM1 := memD mpR1

/-- The type `List` of the output. -/
abbrev iL : InductiveId := ⟨⟨.MPfile .nil, "List"⟩, 0⟩
/-- The client: a closure for the slot of the type, the word `1` of `0`, the empty list, and the object of the list. -/
noncomputable def mpArg : Bld :=
  ctorT (ctorInfo iL 1 3) (consL (papT mpDs boxName) (consL (boxB 1) (consL (ctorT (ctorInfo iL 0 1) (consL (papT mpDs boxName) nilL)) nilL)))
theorem mpArg_eq : DTy.bld mpDs (idOf mp_P) (.list .nat) (.cons 0 .nil) = mpArg := by krfl

steps_def mpB := mpArg mpM1
steps_def mpM2 := memD mpB
theorem mpB_ok : mpB = .ok (mpM2, 66000) := rfl

end KleeneReal.DataMap
