import Middle.E2E.RealCodeAddZero

/-!
# The application of the closure of `add 2` to `0`, evaluated: second part
-/

set_option autoImplicit false

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def a8 := a7
steps_def a9 := a8
steps_def a10 := a9
steps_def a11 := a10
steps_def a12 := a11
steps_def a13 := a12
steps_def a14 := a13
steps_def a15 := a14

theorem zero_b : a7 = a15 := by rw [a8_eq, a9_eq, a10_eq, a11_eq, a12_eq, a13_eq, a14_eq, a15_eq]

end RealCode.Add
