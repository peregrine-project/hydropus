import Middle.E2E.RealCodeAddOneC

/-!
# The application of the closure of `add 2` to `1`, evaluated: last part

`check1`: the runs of the emitted code at `1` return, at the address `66784`.
-/

set_option autoImplicit false

open PureVeir.Compiler (sym)

namespace RealCode.Add

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local cbv_opaque] Std.ExtHashMap.insert Std.ExtHashMap.getD EvalSteps.ofTree
attribute [local cbv_eval] EvalSteps.insert_ofTree EvalSteps.getD_ofTree EvalSteps.empty_eq

steps_def b24 := b23
steps_def b25 := b24
steps_def b26 := b25
steps_def b27 := b26
steps_def b28 := b27
steps_def b29 := b28
steps_def b30 := b29
steps_def b31 := b30
steps_def b32 := b31
steps_def n2 := memOf b32

theorem run_one : KA (sym "pg_apply_1") #[wA 65984, wA 66032] n1 = .ok (n2, #[wA 66784]) := by
  rw [one_a, one_b, one_c, b24_eq, b25_eq, b26_eq, b27_eq, b28_eq, b29_eq, b30_eq, b31_eq, b32_eq]
  rfl

theorem check1 : RunCheck 1 := check_of 1 n1 66032 n2 arg_one run_one

end RealCode.Add
