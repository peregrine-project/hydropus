import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The benchmark `const_fold`: the main term and the hook

Counterpart: none (a test program). -/

open EraseProof EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem cb_main : mainB 300 300 J0.E J0.B gen_cbP.props.2 cbP.e = true := by decide +kernel
theorem cb_hook : hookOn cbP J0.ζ J0.E gen_cbP.props.2 J0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
