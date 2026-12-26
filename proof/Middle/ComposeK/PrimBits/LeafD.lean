import Middle.ComposeK.PrimBits.Leaves

/-! # The leaves 0 to 13 of the ten other operations over `L0`: `add`, `beq`, `ble`, `sub`

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem natLeaf_a₀ : (List.range' 0 5).all natLeafL = true := by decide +kernel
theorem natLeaf_a₁ : (List.range' 5 5).all natLeafL = true := by decide +kernel
theorem natLeaf_a₂ : (List.range' 10 4).all natLeafL = true := by decide +kernel

end Middle.Prim.Bits
