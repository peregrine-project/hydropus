import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.Env.Gen6

/-! # The environment of the program that compares: the operations

The equations of the kernel's operations other than the comparisons, on the literal `G0`.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem ops_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (G0.B op.name).isNone) = true := by
  decide +kernel
theorem ops_ble : bleEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_add : addEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_beq : beqEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_sub : subEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_mul : mulEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_shl : shlEqB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem ops_rest : (powEqB 300 G0.E gen_cmpP.props.2 G0.B &&
    DivGo.divEqB 300 G0.E gen_cmpP.props.2 G0.B && shrEqB 300 G0.E gen_cmpP.props.2 G0.B &&
    ModGo.modEqB 300 G0.E gen_cmpP.props.2 G0.B && GcdFix.gcdEqB 300 G0.E gen_cmpP.props.2 G0.B &&
    BitFix.bitEqB 300 G0.E gen_cmpP.props.2 G0.B ``Nat.land and &&
    BitFix.bitEqB 300 G0.E gen_cmpP.props.2 G0.B ``Nat.lor or &&
    BitFix.bitEqB 300 G0.E gen_cmpP.props.2 G0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.ComposeK.Iface18
