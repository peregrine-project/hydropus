import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.PrimP1.Log2.Gen

/-! # `log2Main 6`: `Nat.decLt`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Log2

set_option Elab.async false

theorem log2_decLt : DecAt L0.E gen_log2A.props.2 L0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.Prim.Log2
