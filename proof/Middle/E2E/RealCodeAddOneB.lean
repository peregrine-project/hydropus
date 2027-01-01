import Middle.E2E.RealCodeAddOne

/-!
# The application of the closure of `add 2` to `1`, evaluated: second part
-/

set_option autoImplicit false

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def b8 := b7
steps_def b9 := b8
steps_def b10 := b9
steps_def b11 := b10
steps_def b12 := b11
steps_def b13 := b12
steps_def b14 := b13
steps_def b15 := b14

theorem one_b : b7 = b15 := by rw [b8_eq, b9_eq, b10_eq, b11_eq, b12_eq, b13_eq, b14_eq, b15_eq]

end RealCode.Add
