import Middle.ComposeK.PrimBits.Runs

/-! # `bitsMain`: `Nat.decLt`, the equation

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Bits

#dec_eqn decLt_eqn ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩

end Middle.Prim.Bits
