import Middle.ComposeK.PrimBits.Env
import Middle.ComposeK.PrimBits.PreSplit

/-! # `bitsMain`: the earlier definition of the declaration 35, `Nat.bitwise`

Counterpart: none (test programs). -/

open Lean

namespace Middle.Prim.Bits

theorem pre_b : preAtB 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P 35 = true := by decide +kernel

end Middle.Prim.Bits
