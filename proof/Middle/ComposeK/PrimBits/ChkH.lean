import Middle.ComposeK.PrimBits.Runs

/-! # `bitsMain`: `Nat.decLe`, the proposition and the proof

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Bits

#dec_prop decLe_prop ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩
#dec_pf decLe_pf ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩

end Middle.Prim.Bits
