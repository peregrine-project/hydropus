import Metalean.Injectivity.Inversion

/-!
# No-confusion of type formers

Two type formers with different heads (sort, Π, inductive, quotient) are never equal as types.
Metalean states the injectivity of each type former (`TypeEq.sort_inj`, `TypeEq.forallE_inj`,
`TypeEq.ind_inj`, `TypeEq.quot_inj` in `Metalean/Injectivity/Inversion.lean`) but no disequality
between them. The proofs follow the route of those lemmas: a type equality equates the values of
both sides in the domain of `Metalean/Injectivity/` (`typeValue_eq`), and the values of type
formers with different heads have different head layers.
-/

namespace EraseProof
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n} {l u : Level ℓ}
  {t₁ α r : Expr ζ ℓ n} {t₁' : Expr ζ ℓ (n + 1)} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {θ : Head ζ .quot}

/-- A sort is not equal, as a type, to a Π-type.
MR pcuic/theories/PCUICConversion.v:326 ws_cumul_pb_Sort_Prod_inv. -/
theorem TypeEq.sort_ne_forallE (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .sort l ≡ .forallE t₁ t₁' typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.sort _), evaluate, eval_pi, pi] at e

/-- A sort is not equal, as a type, to an inductive type.
MR pcuic/theories/PCUICConversion.v:1726 invert_cumul_sort_ind. -/
theorem TypeEq.sort_ne_ind (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .sort l ≡ .ind η s ls ps is typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.sort _), eval_eq E Δ (.ind ..), evaluate, inductiveCode] at e

/-- A Π-type is not equal, as a type, to an inductive type.
MR pcuic/theories/PCUICConversion.v:1700 invert_cumul_prod_ind. -/
theorem TypeEq.forallE_ne_ind (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .forallE t₁ t₁' ≡ .ind η s ls ps is typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.ind ..), evaluate, inductiveCode, eval_pi, pi] at e

/-- A sort is not equal, as a type, to a quotient type (`ML Syntax/Expr.lean:95` `Expr.quot`).
PCUIC has no primitive quotients; analogue of `sort_ne_ind`. -/
theorem TypeEq.sort_ne_quot (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .sort l ≡ .quot θ u α r typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.sort _), eval_eq E Δ (.quot ..), evaluate] at e

/-- A Π-type is not equal, as a type, to a quotient type.
PCUIC has no primitive quotients; analogue of `forallE_ne_ind`. -/
theorem TypeEq.forallE_ne_quot (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) :
    ¬ E[Δ] ⊢ .forallE t₁ t₁' ≡ .quot θ u α r typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.quot ..), evaluate, eval_pi, pi] at e

end EraseProof
