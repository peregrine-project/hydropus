import Middle.ComposeK.Iface19.EnvCB.ValA
import Middle.ComposeK.Iface19.EnvCB.ValB
import Middle.ComposeK.Iface19.EnvCB.ValC

/-! # The value of the benchmark `const_fold`: the run

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem cb_run_tab : evalOnT cbP cbQ 400 4 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel

/-- The conversion checks of the run. -/
theorem cb_qs : ∀ i < cbQ.length, askAt cbP cbQ J0.E gen_cbP.props.2 J0.B i = true
  | 0, _ => cb_q0
  | 1, _ => cb_q1
  | 2, _ => cb_q2
  | 3, _ => cb_q3
  | 4, _ => cb_q4
  | 5, _ => cb_q5
  | 6, _ => cb_q6
  | 7, _ => cb_q7
  | 8, _ => cb_q8
  | 9, _ => cb_q9
  | 10, _ => cb_q10
  | 11, _ => cb_q11
  | 12, _ => cb_q12
  | n + 13, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 13 n))

theorem cb_value : evalOn cbP 400 4 J0.ζ J0.E gen_cbP.props.2 J0.B = true := evalOn_of_tab cb_qs cb_run_tab

end Middle.ComposeK.Iface19
