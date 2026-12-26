import Middle.ComposeK.PrimBits.Runs

/-! # `bitsMain`: `Nat.decLt`, the proposition and the proof

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Bits

#dec_prop decLt_prop ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩
#dec_pf decLt_pf ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩

end Middle.Prim.Bits
