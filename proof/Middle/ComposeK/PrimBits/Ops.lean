import Middle.ComposeK.PrimBits.Env
import Middle.ComposeK.PrimBits.Entry
import Middle.ComposeK.PrimBits.TabK
import Middle.ComposeK.PrimBits.LeafA
import Middle.ComposeK.PrimBits.LeafB
import Middle.ComposeK.PrimBits.LeafC
import Middle.ComposeK.PrimBits.LeafD
import Middle.ComposeK.PrimBits.LeafE
import Middle.ComposeK.PrimBits.LeafF
import Middle.ComposeK.PrimBits.LeafG
import Middle.ComposeK.PrimBits.LeafH
import Middle.ComposeK.PrimBits.LeafI
import Middle.ComposeK.PrimBits.LeafJ
import Middle.ComposeK.PrimBits.LeafK
import Middle.ComposeK.PrimBits.LeafL
import Middle.ComposeK.PrimBits.LeafM
import Middle.ComposeK.PrimBits.LeafN
import Middle.ComposeK.PrimBits.LeafO
import Middle.ComposeK.PrimBits.OpLand
import Middle.ComposeK.PrimBits.OpLor
import Middle.ComposeK.PrimBits.OpXor

/-!
# The equations of the `Nat` operations over `L0`

`eq_land`, `eq_lor`, `eq_xor`: **the equations of `Nat.land`, `Nat.lor`, `Nat.xor` in the environment `L0`**, for all arguments
and with no premise. The leaves of `Nat.bitwise f` are checked once, for a variable `f`. `natOps0`: the ten other operations.

Counterpart: `Feat/PrimEq/NEq.lean`, over the environment `nL`.
-/

open Lean EraseProof EraseProof.MachineEnv AsmNat
open Middle.Prim.Eq

namespace Middle.Prim.Bits

theorem leaf_34 : leafL 34 = true := PF.leafB_of_parts leaf34_a leaf34_b leaf34_c

/-- A list of runs as one run for each number. -/
theorem of_range' {p : Nat → Bool} {a n i : Nat} (h : (List.range' a n).all p = true) (h₁ : a ≤ i) (h₂ : i < a + n) :
    p i = true :=
  List.all_eq_true.1 h i (List.mem_range'_1.2 ⟨h₁, h₂⟩)

theorem leaf_all (i : Nat) (hi : i < PF.nLeaf) : leafL i = true := by
  have hi : i < 37 := hi
  by_cases h0 : i < 10
  · exact of_range' leaf_a (by omega) (by omega)
  by_cases h1 : i < 17
  · exact of_range' leaf_f (by omega) (by omega)
  by_cases h2 : i < 20
  · obtain rfl | rfl | rfl : i = 17 ∨ i = 18 ∨ i = 19 := by omega
    exacts [leaf_17, leaf_18, leaf_19]
  by_cases h3 : i < 22
  · exact of_range' leaf_b₀ (by omega) (by omega)
  by_cases h4 : i < 24
  · exact of_range' leaf_b₁ (by omega) (by omega)
  by_cases h5 : i < 27
  · exact of_range' leaf_b₂ (by omega) (by omega)
  by_cases h6 : i < 29
  · exact of_range' leaf_h₀ (by omega) (by omega)
  by_cases h7 : i < 31
  · exact of_range' leaf_h₁ (by omega) (by omega)
  by_cases h8 : i < 34
  · exact of_range' leaf_h₂ (by omega) (by omega)
  obtain rfl | rfl | rfl : i = 34 ∨ i = 35 ∨ i = 36 := by omega
  exacts [leaf_34, leaf_35, leaf_36]

theorem natLeaf_all (i : Nat) (hi : i < PF.nNat) : natLeafL i = true := by
  have hi : i < 57 := hi
  by_cases h0 : i < 5
  · exact of_range' natLeaf_a₀ (by omega) (by omega)
  by_cases h1 : i < 10
  · exact of_range' natLeaf_a₁ (by omega) (by omega)
  by_cases h2 : i < 14
  · exact of_range' natLeaf_a₂ (by omega) (by omega)
  by_cases h3 : i < 18
  · exact of_range' natLeaf_b₀ (by omega) (by omega)
  by_cases h4 : i < 22
  · exact of_range' natLeaf_b₁ (by omega) (by omega)
  by_cases h5 : i < 26
  · exact of_range' natLeaf_b₂ (by omega) (by omega)
  by_cases h6 : i < 39
  · exact of_range' natLeaf_c (by omega) (by omega)
  by_cases h7 : i < 42
  · exact of_range' natLeaf_d₀ (by omega) (by omega)
  by_cases h8 : i < 45
  · exact of_range' natLeaf_d₁ (by omega) (by omega)
  by_cases h9 : i < 48
  · exact of_range' natLeaf_d₂ (by omega) (by omega)
  · exact of_range' natLeaf_e (by omega) (by omega)

/-- **The equations of the ten other operations over `L0`.** -/
theorem natOps0 : PF.NatOps L0.E L0.B := natOps_of_leafB hE0 tab0_eq natLeaf_all

/-- **`Nat.land` over `L0`**, for all arguments, with no premise. -/
theorem eq_land : OpEqAt L0.E L0.B ``Nat.land opLand :=
  opEqAt_bit_of_leafB hE0 tab0_eq leaf_all opLeaf_land natOps0 rfl fun _ _ => rfl

/-- **`Nat.lor` over `L0`**, for all arguments, with no premise. -/
theorem eq_lor : OpEqAt L0.E L0.B ``Nat.lor opLor :=
  opEqAt_bit_of_leafB hE0 tab0_eq leaf_all opLeaf_lor natOps0 rfl fun _ _ => rfl

/-- **`Nat.xor` over `L0`**, for all arguments, with no premise. -/
theorem eq_xor : OpEqAt L0.E L0.B ``Nat.xor opXor :=
  opEqAt_bit_of_leafB hE0 tab0_eq leaf_all opLeaf_xor natOps0 rfl fun _ _ => rfl

end Middle.Prim.Bits
