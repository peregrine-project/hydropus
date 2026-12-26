import Middle.ComposeK.PrimBits.Runs

/-! # `bitsMain`: `Nat.decEq` and `Nat.decLe`, the equations

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Bits

#dec_eqn decEq_eqn ⟨``Nat.decEq, ``Eq, List.nil⟩
#dec_eqn decLe_eqn ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩

end Middle.Prim.Bits
