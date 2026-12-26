import Middle.ComposeK.PrimBits.Leaves

/-! # `Nat.bitwise f` over `L0`: the leaves 27 to 33

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem leaf_h₀ : (List.range' 27 2).all leafL = true := by decide +kernel
theorem leaf_h₁ : (List.range' 29 2).all leafL = true := by decide +kernel
theorem leaf_h₂ : (List.range' 31 3).all leafL = true := by decide +kernel

end Middle.Prim.Bits
