module

public import Metalean.Injectivity.Inversion
public import Metalean.Typing.Quot

/-!
# Compatibility: `Metalean.Semantics.Inversion`

The earlier kernel proved these inversions in its domain model, which upstream removed. They are
restated with their earlier statements and proved from upstream's injectivity lemmas
(`Defeq.ind_inj`, `TypeEq.sort_inj`, `TypeEq.forallE_inj`, `TypeEq.quot_inj` in
`Metalean/Injectivity/Inversion.lean`). The earlier `TypeEq.rawInterpret_eq`, a statement about
the removed domain model, has no counterpart.
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

theorem Defeq.ind_model_inv {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    {X : Expr ζ ℓ n} :
    EnvWF E →
    E[Δ] ⊢ ok →
    E[Δ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ : X →
    ls₁ = ls₂ ∧
      (∀ p, ∃ t : Expr ζ ℓ n, E[Δ] ⊢ ps₁ p ≡ ps₂ p : t) ∧
      ∀ i, ∃ t : Expr ζ ℓ n, E[Δ] ⊢ is₁ i ≡ is₂ i : t := by
  intro hE hΔ h
  have ⟨hl, hp, hi⟩ := Defeq.ind_inj hE hΔ h
  exact ⟨hl, fun p => ⟨_, hp p⟩, fun i => ⟨_, hi i⟩⟩

theorem TypeEq.sort_model_inj (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Δ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ :=
  TypeEq.sort_inj hE hΔ h

theorem TypeEq.forallE_model_inj
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Δ] ⊢ ok →
    E[Δ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ →
    E[Δ] ⊢ t₁ ≡ t₂ typ ∧ E[Δ.snoc t₁] ⊢ t₁' ≡ t₂' typ ∧ E[Δ.snoc t₂] ⊢ t₁' ≡ t₂' typ :=
  TypeEq.forallE_inj

theorem TypeEq.quot_model_inj
    {η : Head ζ .quot} {u u' : Level ℓ} {α α' r r' : Expr ζ ℓ n} :
    EnvWF E →
    E[Δ] ⊢ ok →
    E[Δ] ⊢ .quot η u α r ≡ .quot η u' α' r' typ →
    u = u' ∧ E[Δ] ⊢ α ≡ α' : .sort u ∧ E[Δ] ⊢ r ≡ r' : Quot.relType α :=
  TypeEq.quot_inj

end Metalean
