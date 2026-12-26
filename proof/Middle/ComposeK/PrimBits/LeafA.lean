import Middle.ComposeK.PrimBits.Leaves

/-! # `Nat.bitwise f` over `L0`: the leaves 0 to 9

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem leaf_a : (List.range' 0 10).all leafL = true := by decide +kernel

end Middle.Prim.Bits
