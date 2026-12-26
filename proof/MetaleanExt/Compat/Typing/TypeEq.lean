module

public import Metalean.Typing.TypeEq
public import Metalean.Typing.Substitution

/-!
# Compatibility: `TypeEq.inst_congr`

Instantiation congruence of type equality: the earlier kernel's `TypeEq.inst_congr₂`, with its
earlier proof, from upstream's `Defeq.inst_congr` (which has the statement of the earlier
`Defeq.inst_congr₂`). The name is the one lean-to-lambdabox uses after the rename of
`inst_congr₂` to upstream's `inst_congr`.
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.inst_congr {t e₁ e₂ : Expr ζ ℓ n}
    {e₁' e₂' : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t] ⊢ e₁' ≡ e₂' typ →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁'.inst e₁ ≡ e₂'.inst e₂ typ := by
  intro h he₁
  induction h using Relation.TransGen.trans_induction_on generalizing e₁ with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (Defeq.inst_congr h he₁)
  | trans _ _ ih₁ ih₂ => exact (ih₁ he₁).trans (ih₂ he₁.right)

end Metalean
