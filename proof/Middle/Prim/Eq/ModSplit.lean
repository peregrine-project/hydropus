import Middle.Prim.Eq.ModParts

/-!
# The judgements 10 to 12 of `Nat.mod` in two runs

Counterpart: `DivM.divEqOn_and`.
-/

open Lean Erasure EraseProof
open Metalean (EnvWF Sigs Env)
open EraseProof.MachineEnv EraseProof.MachineEnv.DivGo EraseProof.MachineEnv.ModGo

namespace Middle.Prim.Eq

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

theorem modEqOn_and {c₁ c₂ c : Atoms ζ → CH ζ → Bool}
    (hc : ∀ A mc, c₁ A mc = true → c₂ A mc = true → c A mc = true)
    (h₁ : modEqOn c₁ B = true) (h₂ : modEqOn c₂ B = true) : modEqOn c B = true := by
  unfold modEqOn at h₁ h₂ ⊢
  generalize B ``Nat.mod = b0, B ``Nat.modCore = b1, B ``Nat.sub = b2, B ``Nat.ble = b3, B ``Nat = b4,
    B ``Bool = b5, restOfM B = b6 at h₁ h₂ ⊢
  split at h₁
  · rfl
  · rename_i k0 n0 ηM k1 n1 ηC k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R
    split at h₁
    · rename_i hn
      simp only [hn, and_self, ite_true] at h₂ ⊢
      generalize natSig? ι = x, boolSig? ι₂ = y at h₁ h₂ ⊢
      split at h₁
      · simp only [Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨h₁.1, hc _ _ h₁.2 h₂.2⟩
      · cases h₁
    · cases h₁
  · cases h₁

/-- Judgements 10 to 12 from 10 and from 11, 12. -/
theorem modEqOn_10 {k : Nat} {hE : EnvWF E} (h₁ : modEqOn (modJs k hE 10 1) B = true)
    (h₂ : modEqOn (modJs k hE 11 2) B = true) : modEqOn (modJs k hE 10 3) B = true :=
  modEqOn_and (fun A mc a b => by
    simp only [modJs, Bool.and_eq_true, Nat.add_zero, Nat.reduceAdd, true_and] at a b ⊢
    exact ⟨⟨a, b.1⟩, b.2⟩) h₁ h₂

end Middle.Prim.Eq
