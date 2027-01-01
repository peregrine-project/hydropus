import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Own.Gen

/-! # The environment of `listMain`: the operations

As `Iface18/Env/{Ops, Dec, DecLt}.lean`, on the literal `L0`. The program has no comparison, so the tests of
`Nat.decEq`, `Nat.decLt` and `Nat.decLe` hold as the operations are not declared.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem ls_all : (kernelOps.all fun op =>
    op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
      moreOps.contains op.name || (decOp? op.name).isSome || (L0.B op.name).isNone) = true := by
  decide +kernel
theorem ls_ble : bleEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_add : addEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_beq : beqEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_sub : subEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_mul : mulEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_shl : shlEqB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_rest : (powEqB 300 L0.E gen_listS.props.2 L0.B &&
    DivGo.divEqB 300 L0.E gen_listS.props.2 L0.B && shrEqB 300 L0.E gen_listS.props.2 L0.B &&
    ModGo.modEqB 300 L0.E gen_listS.props.2 L0.B && GcdFix.gcdEqB 300 L0.E gen_listS.props.2 L0.B &&
    BitFix.bitEqB 300 L0.E gen_listS.props.2 L0.B ``Nat.land and &&
    BitFix.bitEqB 300 L0.E gen_listS.props.2 L0.B ``Nat.lor or &&
    BitFix.bitEqB 300 L0.E gen_listS.props.2 L0.B ``Nat.xor bne) = true := by decide +kernel

/-- The program declares no comparison with a `Decidable` value. -/
theorem ls_noDec : ∀ o ∈ decOps, (L0.B o.op).isNone = true := by decide +kernel

theorem ls_ops : OpsAt L0.E gen_listS.props.2 L0.B where
  all := ls_all
  ble := ls_ble
  add := ls_add
  beq := ls_beq
  sub := ls_sub
  mul := ls_mul
  shl := ls_shl
  rest := ls_rest
  dec o ho := by
    have h := ls_noDec o ho
    constructor <;> simp only [decPart, h, Bool.true_or]

end Middle.ComposeK.Own
