import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Lits
import Middle.ComposeK.Iface19.EnvRS.ValC -- only for the order (memory), see `OpsModH`

/-! # The value of the benchmark `rbmap_beans`: conversion checks 5 to 7

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_q5 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 5 = true := by decide +kernel
theorem rs_q6 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 6 = true := by decide +kernel
theorem rs_q7 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 7 = true := by decide +kernel

end Middle.ComposeK.Iface19
