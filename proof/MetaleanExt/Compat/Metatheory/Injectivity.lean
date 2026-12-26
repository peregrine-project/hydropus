module

public import Metalean.Injectivity.Inversion
public import Metalean.Typing.TypeEq
public import Metalean.Typing.Context
import Metalean.Typing.Substitution

/-!
# Compatibility: `Metalean.Metatheory.Injectivity`

The module of the earlier kernel. `TypeEq.sort_inj`, `TypeEq.forallE_inj`, `Defeq.ind_inj` and
`TypeEq.quot_inj` are upstream's, with the same statements (`Metalean/Injectivity/Inversion.lean`),
and so is `TypeEq.forallE_congr` (`Metalean/Typing/TypeEq.lean`). `TypeEq.instCongr` is restated
with its earlier proof.
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.instCongr {t v : Expr ζ ℓ n}
    {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ v : t →
    E[Γ.snoc t] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ t₁'.inst v ≡ t₂'.inst v typ := by
  intro hΓ hv h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (h.substitution (SubstWF.inst hΓ hv))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Metalean
