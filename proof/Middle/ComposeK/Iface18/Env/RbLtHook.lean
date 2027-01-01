import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface18.EnvRB.Gen5

/-! # The main term and the hook at `rbLtMain 2`

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem rb_main : mainB 300 300 R0.E R0.B gen_rbP.props.2 rbP.e = true := by decide +kernel
theorem rb_hook : hookOn rbP R0.ζ R0.E gen_rbP.props.2 R0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
