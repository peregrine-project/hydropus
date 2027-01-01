import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Lits
import Middle.ComposeK.Iface19.EnvRS.ValA -- only for the order (memory), see `OpsModH`

/-! # The value of the benchmark `rbmap_beans`: conversion checks 1 and 2

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_q1 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 1 = true := by decide +kernel
theorem rs_q2 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 2 = true := by decide +kernel

end Middle.ComposeK.Iface19
