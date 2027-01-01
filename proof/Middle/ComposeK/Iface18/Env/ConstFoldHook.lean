import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface18.EnvCF.Gen4

/-! # The main term and the hook at `constFoldMain 1`

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem cf_main : mainB 300 300 K0.E K0.B gen_cfP.props.2 cfP.e = true := by decide +kernel
theorem cf_hook : hookOn cfP K0.ζ K0.E gen_cfP.props.2 K0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
