import Middle.E2E.RealDataMapRunB

/-!
# A run of the emitted code of `mapS` at a list returns: the application, second part
-/

set_option autoImplicit false

namespace KleeneReal.DataMap

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def mp6 := mp5
steps_def mp7 := mp6
steps_def mp8 := mp7
steps_def mp9 := mp8
steps_def mp10 := mp9
steps_def mp11 := mp10

theorem mp_c : mp5 = mp11 := by rw [mp6_eq, mp7_eq, mp8_eq, mp9_eq, mp10_eq, mp11_eq]

end KleeneReal.DataMap
