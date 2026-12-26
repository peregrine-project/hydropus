import Middle.ComposeK.PrimBits.Env

/-! # `bitsMain`: the types of the operations

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Bits

theorem bits_types : EraseProof.Machine.Iface2.opTypesB 300 L0.E hE0 L0.B = true := by decide +kernel

end Middle.Prim.Bits
