import Middle.E2E.RealDataMapRun

/-!
# A run of the emitted code of `mapS` at a list returns: the application
-/

set_option autoImplicit false

namespace KleeneReal.DataMap
open PureVeir.Compiler (sym)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def mp0 := mpK (sym "pg_apply_1") #[adr 65872, adr 66000] mpM2
steps_def mp1 := mp0
steps_def mp2 := mp1
steps_def mp3 := mp2
steps_def mp4 := mp3
steps_def mp5 := mp4

theorem mp_b : mpK (sym "pg_apply_1") #[adr 65872, adr 66000] mpM2 = mp5 := by
  rw [mp0_eq, mp1_eq, mp2_eq, mp3_eq, mp4_eq, mp5_eq]

end KleeneReal.DataMap
