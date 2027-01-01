import Middle.ComposeK.PrimBits.Env

/-! # `bitsMain`: the first-order types; the operations that the program lacks

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Bits

theorem bits_fo : foChecksB 300 L0.E hE0 L0.B = true := by decide +kernel
theorem bits_none : ((L0.B ``Nat.log2).isNone && (L0.B ``Nat.gcd).isNone) = true := by decide +kernel

/-- The program declares no linked primitive. -/
theorem bits_noK : (AsmNat.natOpsK.all fun op => (L0.B op.name).isNone) = true := by decide +kernel

end Middle.Prim.Bits
