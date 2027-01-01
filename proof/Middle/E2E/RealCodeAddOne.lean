import Middle.E2E.RealCodeAddMain

/-!
# The application of the closure of `add 2` to `1`, evaluated: first part

The client builds the object of `1` at the address `66032` (`arg_one`). Then the stages `b0`, …, `b7` of the evaluation; `RealCodeAddOneB`,
`RealCodeAddOneC` and `RealCodeAddOneD` go on from there.
-/

set_option autoImplicit false

open PureVeir.Compiler (sym)

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def u1 := arg 1 m1
steps_def n1 := memOf u1

theorem arg_one : arg 1 m1 = .ok (n1, 66032) := by rw [u1_eq]; rfl

steps_def b0 := KA (sym "pg_apply_1") #[wA 65984, wA 66032] n1
steps_def b1 := b0
steps_def b2 := b1
steps_def b3 := b2
steps_def b4 := b3
steps_def b5 := b4
steps_def b6 := b5
steps_def b7 := b6

theorem one_a : KA (sym "pg_apply_1") #[wA 65984, wA 66032] n1 = b7 := by
  rw [b0_eq, b1_eq, b2_eq, b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]

end RealCode.Add
