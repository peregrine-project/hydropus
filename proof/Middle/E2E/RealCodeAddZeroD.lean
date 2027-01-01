import Middle.E2E.RealCodeAddZeroC

/-!
# The application of the closure of `add 2` to `0`, evaluated: last part

`check0`: the runs of the emitted code at `0` return, at the address `66752`.
-/

set_option autoImplicit false

open PureVeir.Compiler (sym)

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def a24 := a23
steps_def a25 := a24
steps_def a26 := a25
steps_def a27 := a26
steps_def a28 := a27
steps_def a29 := a28
steps_def a30 := a29
steps_def a31 := a30
steps_def m2 := memOf a31

theorem run_zero : KA (sym "pg_apply_1") #[wA 65984, wA 1] m1 = .ok (m2, #[wA 66752]) := by
  rw [zero_a, zero_b, zero_c, a24_eq, a25_eq, a26_eq, a27_eq, a28_eq, a29_eq, a30_eq, a31_eq]
  rfl

theorem check0 : RunCheck 0 := check_of 0 m1 1 m2 rfl run_zero

end RealCode.Add
