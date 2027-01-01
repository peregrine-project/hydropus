import Middle.E2E.RealCodeAddMain

/-!
# The application of the closure of `add 2` to `0`, evaluated: first part

The stages `a0`, …, `a7` of the evaluation; `RealCodeAddZeroB`, `RealCodeAddZeroC` and `RealCodeAddZeroD` go on from there.
-/

set_option autoImplicit false

open PureVeir.Compiler (sym)

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def a0 := KA (sym "pg_apply_1") #[wA 65984, wA 1] m1
steps_def a1 := a0
steps_def a2 := a1
steps_def a3 := a2
steps_def a4 := a3
steps_def a5 := a4
steps_def a6 := a5
steps_def a7 := a6

theorem zero_a : KA (sym "pg_apply_1") #[wA 65984, wA 1] m1 = a7 := by
  rw [a0_eq, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq]

end RealCode.Add
