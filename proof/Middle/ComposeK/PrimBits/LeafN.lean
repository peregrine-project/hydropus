import Middle.ComposeK.PrimBits.Leaves

/-! # The leaves 26 to 38 over `L0`: `Nat.div`

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem natLeaf_c : (List.range' 26 13).all natLeafL = true := by decide +kernel

end Middle.Prim.Bits
