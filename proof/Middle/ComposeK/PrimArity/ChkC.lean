import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: `Nat.decEq`, the first-order types and the types of the operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Arity

set_option Elab.async false

theorem arity_decEq : DecAt L0.E gen_arityA.props.2 L0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem arity_fo : foChecksB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel
theorem arity_types : EraseProof.Machine.Iface2.opTypesB 300 L0.E gen_arityA.props.2 L0.B = true := by
  decide +kernel

end Middle.Prim.Arity
