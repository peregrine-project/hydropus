import Middle.ComposeK.PrimBits.Gen
import Middle.ComposeK.PrimBits.Src
import Middle.ComposeK.Iface18.CkptOps

/-! # `bitsMain`: the environment is well-formed

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Bits

/-- The environment of `L0` is well-formed. -/
theorem hE0 : Metalean.EnvWF L0.E := (gen_bits bitsMainS.e).props.2

end Middle.Prim.Bits
