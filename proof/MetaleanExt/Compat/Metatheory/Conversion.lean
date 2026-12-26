module

public import Metalean.Typing.Context
public import Metalean.Typing.Env.Defs
public import Metalean.Typing.TypeEq
public import Metalean.Injectivity.Inversion

/-!
# Compatibility: `Metalean.Metatheory.Conversion`

The module of the earlier kernel: congruence of `Π` in the domain under type equality. The
statements are the earlier ones; `TypeEq.forallE_dom_congr` keeps its earlier proof (with
upstream's `TypeEq.sort_uniq`), and `TypeEq.forallE_congr'` is upstream's `TypeEq.forallE_congr`,
which no longer needs the environment and context hypotheses.
-/
@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.forallE_dom_congr
    {t₁ t₂ : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ t' typ →
    E[Γ] ⊢ .forallE t₁ t' ≡ .forallE t₂ t' typ :=
  fun hE hΓ hd hc =>
    have ⟨_, hdl⟩ := hd.sort_uniq hE hΓ
    have ⟨_, hcl₁⟩ := hc
    have hcl₂ := Defeq.snocConvTy hd hcl₁
    .ofDefEq (.forallEDF hdl hcl₁ hcl₂)

theorem TypeEq.forallE_congr'
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ :=
  fun _ _ hd hc => TypeEq.forallE_congr hd hc

end Metalean
