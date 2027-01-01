import Middle.ComposeK.Iface18.EnvRB.ValA
import Middle.ComposeK.Iface18.EnvRB.ValB
import Middle.ComposeK.Iface18.EnvRB.ValC

/-! # The value of `rbLtMain 2`

The run with the table of its conversion checks, which are proved in the modules `EnvRB/Val*`.

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface19

set_option Elab.async false

theorem rb_run_tab : evalOnT rbP rbQ 400 3 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel

/-- The conversion checks of the run. -/
theorem rb_qs : ∀ i < rbQ.length, askAt rbP rbQ R0.E gen_rbP.props.2 R0.B i = true
  | 0, _ => rb_q0
  | 1, _ => rb_q1
  | 2, _ => rb_q2
  | 3, _ => rb_q3
  | 4, _ => rb_q4
  | 5, _ => rb_q5
  | 6, _ => rb_q6
  | 7, _ => rb_q7
  | 8, _ => rb_q8
  | n + 9, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 9 n))

theorem rb_value : evalOn rbP 400 3 R0.ζ R0.E gen_rbP.props.2 R0.B = true := evalOn_of_tab rb_qs rb_run_tab

end Middle.ComposeK.Iface18
