import Middle.E2E.RealDataSwapRunC

/-!
# A run of the emitted code of `swapN` at a pair returns: the application, third part
-/

set_option autoImplicit false

namespace KleeneReal.DataRev

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def sw12 := sw11
steps_def sw13 := sw12
steps_def sw14 := sw13
steps_def sw15 := sw14
steps_def sw16 := sw15
steps_def sw17 := sw16

theorem sw_d : sw11 = sw17 := by rw [sw12_eq, sw13_eq, sw14_eq, sw15_eq, sw16_eq, sw17_eq]

end KleeneReal.DataRev
