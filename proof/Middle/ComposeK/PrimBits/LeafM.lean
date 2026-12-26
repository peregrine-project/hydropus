import Middle.ComposeK.PrimBits.Leaves

/-! # The leaves 14 to 25 over `L0`: `mul`, `shiftLeft`, `pow`, `shiftRight`

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem natLeaf_b₀ : (List.range' 14 4).all natLeafL = true := by decide +kernel
theorem natLeaf_b₁ : (List.range' 18 4).all natLeafL = true := by decide +kernel
theorem natLeaf_b₂ : (List.range' 22 4).all natLeafL = true := by decide +kernel

end Middle.Prim.Bits
