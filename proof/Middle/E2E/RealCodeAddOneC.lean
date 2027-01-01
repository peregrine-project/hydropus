import Middle.E2E.RealCodeAddOneB

/-!
# The application of the closure of `add 2` to `1`, evaluated: third part
-/

set_option autoImplicit false

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def b16 := b15
steps_def b17 := b16
steps_def b18 := b17
steps_def b19 := b18
steps_def b20 := b19
steps_def b21 := b20
steps_def b22 := b21
steps_def b23 := b22

theorem one_c : b15 = b23 := by rw [b16_eq, b17_eq, b18_eq, b19_eq, b20_eq, b21_eq, b22_eq, b23_eq]

end RealCode.Add
