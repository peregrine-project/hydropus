import Middle.ComposeK.PrimBits.Leaves

/-! # The leaves 48 to 56 over `L0`: `Nat.mod`, second part

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem natLeaf_e : (List.range' 48 9).all natLeafL = true := by decide +kernel

end Middle.Prim.Bits
