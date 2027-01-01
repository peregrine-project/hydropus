import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Lits
import Middle.ComposeK.Iface19.EnvRS.ValB -- only for the order (memory), see `OpsModH`

/-! # The value of the benchmark `rbmap_beans`: conversion checks 3 and 4

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_q3 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 3 = true := by decide +kernel
theorem rs_q4 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 4 = true := by decide +kernel

end Middle.ComposeK.Iface19
