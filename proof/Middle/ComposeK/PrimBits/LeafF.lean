import Middle.ComposeK.PrimBits.Leaves

/-! # `Nat.bitwise f` over `L0`: the leaves 10 to 16

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem leaf_f : (List.range' 10 7).all leafL = true := by decide +kernel

end Middle.Prim.Bits
