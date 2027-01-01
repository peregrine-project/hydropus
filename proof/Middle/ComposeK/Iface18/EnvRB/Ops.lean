import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvRB.Gen5

/-! # The environment of `rbLtMain`: the operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem rb_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (R0.B op.name).isNone) = true := by
  decide +kernel
theorem rb_ble : bleEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_add : addEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_beq : beqEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_sub : subEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_mul : mulEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_shl : shlEqB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel
theorem rb_rest : (powEqB 300 R0.E gen_rbP.props.2 R0.B &&
    DivGo.divEqB 300 R0.E gen_rbP.props.2 R0.B && shrEqB 300 R0.E gen_rbP.props.2 R0.B &&
    ModGo.modEqB 300 R0.E gen_rbP.props.2 R0.B && GcdFix.gcdEqB 300 R0.E gen_rbP.props.2 R0.B &&
    BitFix.bitEqB 300 R0.E gen_rbP.props.2 R0.B ``Nat.land and &&
    BitFix.bitEqB 300 R0.E gen_rbP.props.2 R0.B ``Nat.lor or &&
    BitFix.bitEqB 300 R0.E gen_rbP.props.2 R0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.ComposeK.Iface18
