import Middle.ComposeK.PrimBits.Leaves

/-! # The six leaves of `Nat.xor` over `L0`

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

theorem opLeaf_xor : opLeafL ``Nat.xor bne = true := by decide +kernel

end Middle.Prim.Bits
