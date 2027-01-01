import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.Ops
import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The environment of the benchmark `const_fold`: three operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem cb_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (J0.B op.name).isNone) = true := by
  decide +kernel
theorem cb_ble : bleEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel
theorem cb_add : addEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel
theorem cb_beq : beqEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
