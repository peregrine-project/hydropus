import Middle.ComposeK.PrimBits.Leaves

/-! # `Nat.bitwise f` over `L0`: leaf 34, part 0

Leaf 34 is the step of the fixed point, unfolded once; its check is in three parts (`LeafC`, `LeafI`, `LeafJ`).

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem leaf34_a : leaf34 0 = true := by decide +kernel

end Middle.Prim.Bits
