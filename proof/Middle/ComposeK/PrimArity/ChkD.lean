import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: the comparisons `Nat.decLt` and `Nat.decLe`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Arity

set_option Elab.async false

theorem arity_decLt : DecAt L0.E gen_arityA.props.2 L0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem arity_decLe : DecAt L0.E gen_arityA.props.2 L0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.Prim.Arity
