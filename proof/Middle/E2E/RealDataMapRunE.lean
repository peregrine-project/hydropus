import Middle.E2E.RealDataMapRunD

/-!
# A run of the emitted code of `mapS` at a list returns: the application, fourth part
-/

set_option autoImplicit false

namespace KleeneReal.DataMap

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def mp18 := mp17
steps_def mp19 := mp18
steps_def mp20 := mp19
steps_def mp21 := mp20

theorem mp_e : mp17 = mp21 := by rw [mp18_eq, mp19_eq, mp20_eq, mp21_eq]

end KleeneReal.DataMap
