import EraseProof.Core.Route6.Card3L

/-!
# `TeleTypeEq` entrywise, in a prefix of the left telescope

`TeleTypeEq.entry` (`Card3L.lean`) gives the conversion of the entries at position `p` in
`Γ ++ Δp` for some telescope `Δp`. `TeleTypeEq.entry_prefix` states which: `Δp` is the prefix of
the left telescope before `p` (`Δ = Δp ++ Δq`), as the definition of `TeleTypeEq` has it. This is
the form in which a typed substitution of the prefix (the parameters of a block) carries the
conversion to the instantiated entries (`Metalean.TypeEq.substitution`), as needed to inhabit a
constructor's telescope from the Lean side. Counterpart: none.
-/

open Metalean (EnvWF Defeq TypeEq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **`TeleTypeEq` entrywise in the prefix of the left telescope.** -/
theorem TeleTypeEq.entry_prefix {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      ∀ {p : Nat} (hn : n ≤ p) (hp : p < m),
        ∃ (Δp : Metalean.Ctx ζ ℓ n p) (Δq : Metalean.Ctx ζ ℓ p m), Δ = Δp ++ Δq ∧
          E[Γ ++ Δp] ⊢ Δ.entry hn hp ≡ Δ'.entry hn hp typ
  | _, _, _, .nil, p, hn, hp => absurd hp (by omega)
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Δ') (t := t) (t' := t') hΔ ht, p, hn, hp => by
    by_cases hpm : p = m₀
    · subst hpm
      exact ⟨Δ, Tele.nil.snoc t, rfl, by simpa only [Metalean.Ctx.entry_snoc_self] using ht⟩
    · obtain ⟨Δp, Δq, hΔeq, h⟩ := TeleTypeEq.entry_prefix hΔ hn (by omega : p < m₀)
      refine ⟨Δp, Δq.snoc t, by rw [hΔeq]; rfl, ?_⟩
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
        Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact h

end Middle.Feat.BrecOn
