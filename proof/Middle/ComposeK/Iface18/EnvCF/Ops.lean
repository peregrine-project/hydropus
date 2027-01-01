import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvCF.Gen4

/-! # The environment of `constFoldMain`: the operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem cf_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (K0.B op.name).isNone) = true := by
  decide +kernel
theorem cf_ble : bleEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_add : addEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_beq : beqEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_sub : subEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_mul : mulEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_shl : shlEqB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel
theorem cf_rest : (powEqB 300 K0.E gen_cfP.props.2 K0.B &&
    DivGo.divEqB 300 K0.E gen_cfP.props.2 K0.B && shrEqB 300 K0.E gen_cfP.props.2 K0.B &&
    ModGo.modEqB 300 K0.E gen_cfP.props.2 K0.B && GcdFix.gcdEqB 300 K0.E gen_cfP.props.2 K0.B &&
    BitFix.bitEqB 300 K0.E gen_cfP.props.2 K0.B ``Nat.land and &&
    BitFix.bitEqB 300 K0.E gen_cfP.props.2 K0.B ``Nat.lor or &&
    BitFix.bitEqB 300 K0.E gen_cfP.props.2 K0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.ComposeK.Iface18
