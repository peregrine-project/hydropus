import EraseProof.Machine.Iface2.OpTypes
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: the types of the operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

theorem gcd_types :
    EraseProof.Machine.Iface2.opTypesB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel

end Middle.Prim.Gcd
