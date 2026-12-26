import Middle.ComposeK.PrimBits.Env
import Middle.ComposeK.PrimBits.PreSplit

/-! # `bitsMain`: the earlier definitions of the declarations 36 to 196

Counterpart: none (test programs). -/

open Lean

namespace Middle.Prim.Bits

theorem pre_c₀ : (List.range' 36 24).all (preAtB 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P) = true := by
  decide +kernel
theorem pre_c₁ : (List.range' 60 137).all (preAtB 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P) = true := by
  decide +kernel

end Middle.Prim.Bits
