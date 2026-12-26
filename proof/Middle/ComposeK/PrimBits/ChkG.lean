import Middle.ComposeK.PrimBits.Runs

/-! # `bitsMain`: `Nat.decEq`, the proposition and the proof

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Bits

#dec_prop decEq_prop ⟨``Nat.decEq, ``Eq, List.nil⟩
#dec_pf decEq_pf ⟨``Nat.decEq, ``Eq, List.nil⟩

end Middle.Prim.Bits
