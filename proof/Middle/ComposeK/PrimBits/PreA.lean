import Middle.ComposeK.PrimBits.Env
import Middle.ComposeK.PrimBits.PreSplit

/-! # `bitsMain`: the earlier definitions of the declarations 0 to 34

Counterpart: none (test programs). -/

open Lean

namespace Middle.Prim.Bits

theorem pre_a₀ : (List.range' 0 10).all (preAtB 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P) = true := by
  decide +kernel
theorem pre_a₁ : (List.range' 10 25).all (preAtB 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P) = true := by
  decide +kernel

end Middle.Prim.Bits
