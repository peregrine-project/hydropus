import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.Ops
import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsB -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: `Nat.ble`, `Nat.add`

The other operations are in the modules `OpsB`, `OpsC` and `OpsModA` to `OpsModH`.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (U0.B op.name).isNone) = true := by
  decide +kernel
theorem rs_ble : bleEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel
theorem rs_add : addEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
