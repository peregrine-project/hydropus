import Middle.ComposeK.Iface19.EnvRS.ValA
import Middle.ComposeK.Iface19.EnvRS.ValB
import Middle.ComposeK.Iface19.EnvRS.ValC
import Middle.ComposeK.Iface19.EnvRS.ValD
import Middle.ComposeK.Iface19.EnvRS.ValE

/-! # The value of the benchmark `rbmap_beans`: the run

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_run_tab : evalOnT rsP rsQ 400 1 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

/-- The conversion checks of the run. -/
theorem rs_qs : ∀ i < rsQ.length, askAt rsP rsQ U0.E gen_rsP.props.2 U0.B i = true
  | 0, _ => rs_q0
  | 1, _ => rs_q1
  | 2, _ => rs_q2
  | 3, _ => rs_q3
  | 4, _ => rs_q4
  | 5, _ => rs_q5
  | 6, _ => rs_q6
  | 7, _ => rs_q7
  | 8, _ => rs_q8
  | 9, _ => rs_q9
  | n + 10, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 10 n))

theorem rs_value : evalOn rsP 400 1 U0.ζ U0.E gen_rsP.props.2 U0.B = true := evalOn_of_tab rs_qs rs_run_tab

end Middle.ComposeK.Iface19
