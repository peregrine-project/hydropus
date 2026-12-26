import Middle.ComposeK.PrimBits.Leaves

/-! # `Nat.bitwise f` over `L0`: the leaves 20 to 26

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem leaf_b₀ : (List.range' 20 2).all leafL = true := by decide +kernel
theorem leaf_b₁ : (List.range' 22 2).all leafL = true := by decide +kernel
theorem leaf_b₂ : (List.range' 24 3).all leafL = true := by decide +kernel

end Middle.Prim.Bits
