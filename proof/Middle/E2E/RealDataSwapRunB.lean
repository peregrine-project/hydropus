import Middle.E2E.RealDataSwapRun

/-!
# A run of the emitted code of `swapN` at a pair returns: the application
-/

set_option autoImplicit false

namespace KleeneReal.DataRev
open PureVeir.Compiler (sym)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def sw0 := swK (sym "pg_apply_1") #[adr 65936, adr 66032] swM2
steps_def sw1 := sw0
steps_def sw2 := sw1
steps_def sw3 := sw2
steps_def sw4 := sw3
steps_def sw5 := sw4

theorem sw_b : swK (sym "pg_apply_1") #[adr 65936, adr 66032] swM2 = sw5 := by
  rw [sw0_eq, sw1_eq, sw2_eq, sw3_eq, sw4_eq, sw5_eq]

end KleeneReal.DataRev
