import Middle.ComposeK.PrimBits.Leaves

/-! # The table `T0` is the table of `L0`

Counterpart: none (a test program). -/

namespace Middle.Prim.Bits

open Middle.Prim.Eq

theorem tab0_run : PF.tabX L0.E T0 0 300 = true := by decide +kernel
theorem tab0_len : PF.lenB L0.ζ 300 = true := by decide +kernel

theorem tab0_eq : tab0 = PF.Tab.std L0.E := PF.Tab.lit_eqX1 tab0_run tab0_len

end Middle.Prim.Bits
