import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface19.EnvRS.Gen

/-! # The benchmark `rbmap_beans`: the main term and the hook

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_main : mainB 300 300 U0.E U0.B gen_rsP.props.2 rsP.e = true := by decide +kernel
theorem rs_hook : hookOn rsP U0.ζ U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
