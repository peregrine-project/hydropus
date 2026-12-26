import Middle.ComposeK.PrimBits.Leaves

/-! # The leaves 39 to 47 over `L0`: `Nat.mod`, first part

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem natLeaf_d₀ : (List.range' 39 3).all natLeafL = true := by decide +kernel
theorem natLeaf_d₁ : (List.range' 42 3).all natLeafL = true := by decide +kernel
theorem natLeaf_d₂ : (List.range' 45 3).all natLeafL = true := by decide +kernel

end Middle.Prim.Bits
