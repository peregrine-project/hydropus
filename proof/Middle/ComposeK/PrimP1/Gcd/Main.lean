import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # `gcdMain 6`: the main term, the hook and the value on the environment

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Gcd

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem gcd_main : mainB 300 300 D0.E D0.B gen_gcdA.props.2 gcdA.e = true := by decide +kernel
theorem gcd_hook : hookOn gcdA D0.ζ D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel
theorem gcd_value : evalOn gcdA 400 2 D0.ζ D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel

end Middle.Prim.Gcd
