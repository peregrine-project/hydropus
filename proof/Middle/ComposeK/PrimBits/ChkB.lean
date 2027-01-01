import Middle.ComposeK.PrimBits.PreA
import Middle.ComposeK.PrimBits.PreB
import Middle.ComposeK.PrimBits.PreC

/-! # `bitsMain`: the earlier definitions

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Bits

theorem bitsP_length : bitsA.P.length = 197 := by decide +kernel

theorem bitsP_single : singleBlocksC bitsA.P = true := by decide +kernel

theorem bits_pre : (preDefsCheck 300 300 L0.E L0.B hE0 bitsA.view bitsA.cfg bitsA.P).toBool = true := by
  refine preDefsCheck_of_parts _ _ _ _ _ _ _ bitsP_single fun i hi => ?_
  rw [bitsP_length] at hi
  have hr {p : Nat → Bool} {a n : Nat} (h : (List.range' a n).all p = true) (h₁ : a ≤ i) (h₂ : i < a + n) :
      p i = true := List.all_eq_true.1 h i (List.mem_range'_1.2 ⟨h₁, h₂⟩)
  by_cases h0 : i < 10
  · exact hr pre_a₀ (by omega) (by omega)
  by_cases h1 : i < 35
  · exact hr pre_a₁ (by omega) (by omega)
  by_cases h2 : i = 35
  · exact h2 ▸ pre_b
  by_cases h3 : i < 60
  · exact hr pre_c₀ (by omega) (by omega)
  · exact hr pre_c₁ (by omega) (by omega)

end Middle.Prim.Bits
