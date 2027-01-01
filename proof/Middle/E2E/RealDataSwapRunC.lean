import Middle.E2E.RealDataSwapRunB

/-!
# A run of the emitted code of `swapN` at a pair returns: the application, second part
-/

set_option autoImplicit false

namespace KleeneReal.DataRev

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def sw6 := sw5
steps_def sw7 := sw6
steps_def sw8 := sw7
steps_def sw9 := sw8
steps_def sw10 := sw9
steps_def sw11 := sw10

theorem sw_c : sw5 = sw11 := by rw [sw6_eq, sw7_eq, sw8_eq, sw9_eq, sw10_eq, sw11_eq]

end KleeneReal.DataRev
