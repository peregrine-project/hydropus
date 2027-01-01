import Middle.E2E.RealDataMapRunC

/-!
# A run of the emitted code of `mapS` at a list returns: the application, third part
-/

set_option autoImplicit false

namespace KleeneReal.DataMap

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def mp12 := mp11
steps_def mp13 := mp12
steps_def mp14 := mp13
steps_def mp15 := mp14
steps_def mp16 := mp15
steps_def mp17 := mp16

theorem mp_d : mp11 = mp17 := by rw [mp12_eq, mp13_eq, mp14_eq, mp15_eq, mp16_eq, mp17_eq]

end KleeneReal.DataMap
