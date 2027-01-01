import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.Ops
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: the operations without `Nat.mod` and `Nat.gcd`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (D0.B op.name).isNone) = true := by
  decide +kernel
theorem gcd_ble : bleEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel
theorem gcd_add : addEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel

end Middle.Prim.Gcd
