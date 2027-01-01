import Middle.E2E.RealCodeAddZeroB

/-!
# The application of the closure of `add 2` to `0`, evaluated: third part
-/

set_option autoImplicit false

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def a16 := a15
steps_def a17 := a16
steps_def a18 := a17
steps_def a19 := a18
steps_def a20 := a19
steps_def a21 := a20
steps_def a22 := a21
steps_def a23 := a22

theorem zero_c : a15 = a23 := by rw [a16_eq, a17_eq, a18_eq, a19_eq, a20_eq, a21_eq, a22_eq, a23_eq]

end RealCode.Add
