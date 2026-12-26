import EraseProof.Core.Route6.Card5R

/-!
# Several entries of a telescope replaced by closed types, `TeleTypeEq` kept

`TeleTypeEq.setE_of_prefix` (`Card5R.lean`) replaces one entry of the right telescope `Θ` by an
equal type, the conversion being asked in a prefix with the left telescope's entries. The
conversions of several entries can all be taken from the original `Θ`: replacing the entry at `p`
leaves every other entry unchanged (`Ctx.entry_setE_of_ne`), and the conversion of an entry is
asked in the left telescope's prefix, which no replacement touches. So the replacements iterate.

* `TeleTypeEq.setClosed`: every position `p < m` of a decidable set `S` whose entry of `Θ` is an
  equal type, in the left prefix, to the weakening of a closed type `A` with a closed inhabitant
  can be replaced by that weakening at once; the other entries are kept.

Counterpart: none (route 6 of the A16 has none; PCUIC's strengthening needs no
inhabitant).
-/

open Metalean (EnvWF Defeq TypeEq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- The data of one closed replacement at position `p` of `Θ` (left telescope `L`): a closed type
`A` with a closed inhabitant `x`, and the conversion of `Θ`'s entry at `p` to `A.wkClosed` in a
prefix with `L`'s entries before `p`. -/
def ClosedAt (E : Metalean.Env ζ) {ℓ m : Nat} (L Θ : Metalean.Ctx ζ ℓ 0 m) (p : Nat)
    (hp : p < m) : Prop :=
  ∃ (A x : Metalean.Expr ζ ℓ 0) (Δp₀ : Metalean.Ctx ζ ℓ 0 p), E[.nil] ⊢ x : A ∧
    (∀ (q : Nat) (hq : 0 ≤ q) (hqp : q < p), Δp₀.entry hq hqp = L.entry hq (Nat.lt_trans hqp hp)) ∧
    E[(.nil : Metalean.Ctx ζ ℓ 0 0) ++ Δp₀] ⊢ Θ.entry (Nat.zero_le _) hp ≡ A.wkClosed typ

/-- **The replacements below a bound**: the positions `p < N` of `S` replaced. -/
theorem TeleTypeEq.setClosedBelow {ℓ m : Nat} {L Θ : Metalean.Ctx ζ ℓ 0 m}
    (hΘ : TeleTypeEq E .nil L Θ) (S : Nat → Prop) [DecidablePred S]
    (hS : ∀ (p : Nat) (hp : p < m), S p → ClosedAt E L Θ p hp) :
    ∀ N : Nat, ∃ Θ' : Metalean.Ctx ζ ℓ 0 m, TeleTypeEq E .nil L Θ' ∧
      (∀ (p : Nat) (hp : p < m), p < N → S p → ∃ (A x : Metalean.Expr ζ ℓ 0),
        E[.nil] ⊢ x : A ∧ Θ'.entry (Nat.zero_le _) hp = A.wkClosed) ∧
      (∀ (p : Nat) (hp : p < m), (N ≤ p ∨ ¬ S p) →
        Θ'.entry (Nat.zero_le _) hp = Θ.entry (Nat.zero_le _) hp) := by
  intro N
  induction N with
  | zero => exact ⟨Θ, hΘ, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨Θ₁, hΘ₁, hset, hkeep⟩ := ih
    by_cases hN : N < m ∧ S N
    · obtain ⟨hNm, hSN⟩ := hN
      obtain ⟨A, x, Δp₀, hx, hag, hconv⟩ := hS N hNm hSN
      have hk : Θ₁.entry (Nat.zero_le _) hNm = Θ.entry (Nat.zero_le _) hNm :=
        hkeep N hNm (.inl (Nat.le_refl _))
      refine ⟨Ctx.setE (A.wkClosed (n := N)) Θ₁,
        hΘ₁.setE_of_prefix (Nat.zero_le _) hNm _ Δp₀ hag (by rw [hk]; exact hconv),
        fun p hp hpN hSp => ?_, fun p hp hpS => ?_⟩
      · by_cases hpe : p = N
        · subst hpe
          exact ⟨A, x, hx, Ctx.entry_setE_self _ Θ₁ _ _⟩
        · rw [Ctx.entry_setE_of_ne _ hpe]
          exact hset p hp (by omega) hSp
      · have hpe : p ≠ N := by
          rintro rfl
          rcases hpS with h | h
          · omega
          · exact h hSN
        rw [Ctx.entry_setE_of_ne _ hpe]
        exact hkeep p hp (hpS.imp (fun h => by omega) id)
    · refine ⟨Θ₁, hΘ₁, fun p hp hpN hSp => ?_, fun p hp hpS => ?_⟩
      · by_cases hpe : p = N
        · subst hpe
          exact absurd ⟨hp, hSp⟩ hN
        · exact hset p hp (by omega) hSp
      · refine hkeep p hp ?_
        rcases hpS with h | h
        · exact .inl (by omega)
        · exact .inr h

/-- **`TeleTypeEq.setClosed`**: every position of `S` replaced by its closed type. -/
theorem TeleTypeEq.setClosed {ℓ m : Nat} {L Θ : Metalean.Ctx ζ ℓ 0 m}
    (hΘ : TeleTypeEq E .nil L Θ) (S : Nat → Prop) [DecidablePred S]
    (hS : ∀ (p : Nat) (hp : p < m), S p → ClosedAt E L Θ p hp) :
    ∃ Θ' : Metalean.Ctx ζ ℓ 0 m, TeleTypeEq E .nil L Θ' ∧
      (∀ (p : Nat) (hp : p < m), S p → ∃ (A x : Metalean.Expr ζ ℓ 0),
        E[.nil] ⊢ x : A ∧ Θ'.entry (Nat.zero_le _) hp = A.wkClosed) ∧
      (∀ (p : Nat) (hp : p < m), ¬ S p →
        Θ'.entry (Nat.zero_le _) hp = Θ.entry (Nat.zero_le _) hp) := by
  obtain ⟨Θ', h1, h2, h3⟩ := hΘ.setClosedBelow S hS m
  exact ⟨Θ', h1, fun p hp hSp => h2 p hp hp hSp, fun p hp hSp => h3 p hp (.inr hSp)⟩

end Middle.Feat.BrecOn
