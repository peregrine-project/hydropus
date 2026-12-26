import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Lits

/-! # The value of the benchmark `rbmap_beans`: conversion check 0

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

theorem rs_q0 : askAt rsP rsQ U0.E gen_rsP.props.2 U0.B 0 = true := by decide +kernel

end Middle.ComposeK.Iface19
