import NaturalModel.CanEnc
import NaturalModel.Struct3.Fund
import Mathlib.Data.Set.Countable

/-!
# The terms of an environment signature are countable

Heads are determined by their position `Can.hdepth` in the environment signature, and expressions
by their tree `Can.eraw`, which `Can.rcode` codes into `ℕ`. Levels are a quotient of the countable
type of raw levels, and contexts are iterated pairs of a context and a term.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.ExprCount

open Metalean NaturalModel.Can

/-- The heads of one signature, with their inductive signature, are countable. -/
theorem countable_indHead (ζ : Sigs) : Countable (Σ ι : IndSig, Head ζ (.inductive ι)) := by
  refine Function.Injective.countable (f := fun p => hdepth p.2) ?_
  rintro ⟨ι, η⟩ ⟨ι', η'⟩ h
  obtain ⟨hs, hη⟩ := hdepth_inj η η' h
  cases hs
  cases hη
  rfl

/-- The constant heads are countable. -/
theorem countable_constHead (ζ : Sigs) :
    Countable (Σ (k : ConstKind) (nl : ℕ), Head ζ (.const k nl)) := by
  refine Function.Injective.countable (f := fun p => hdepth p.2.2) ?_
  rintro ⟨k, nl, η⟩ ⟨k', nl', η'⟩ h
  obtain ⟨hs, hη⟩ := hdepth_inj η η' h
  cases hs
  cases hη
  rfl

/-- The quotient heads are countable. -/
theorem countable_quotHead (ζ : Sigs) : Countable (Head ζ .quot) :=
  Function.Injective.countable (f := hdepth) fun η η' h => eq_of_heq (hdepth_inj η η' h).2

theorem countable_level (ℓ : ℕ) : Countable (Level ℓ) :=
  inferInstance

/-- **The terms are countable.** -/
theorem countable_expr (ζ : Sigs) (ℓ n : ℕ) : Countable (Expr ζ ℓ n) :=
  Function.Injective.countable (f := fun e => rcode (eraw e)) fun e₁ e₂ h =>
    eraw_inj e₁ e₂ (rcode_inj _ _ h)

/-- The contexts are countable. -/
theorem countable_ctx (ζ : Sigs) (ℓ : ℕ) : ∀ n, Countable (Ctx ζ ℓ 0 n)
  | 0 => by
    have : Subsingleton (Ctx ζ ℓ 0 0) := ⟨fun Γ Δ => by
      cases Γ
      cases Δ
      rfl⟩
    infer_instance
  | n + 1 => by
    have := countable_ctx ζ ℓ n
    have := countable_expr ζ ℓ n
    refine Function.Injective.countable
      (f := fun Γ : Ctx ζ ℓ 0 (n + 1) =>
        match Γ with
        | .snoc Δ t => (Δ, t)) ?_
    intro Γ Γ' h
    cases Γ
    cases Γ'
    cases h
    rfl

end NaturalModel.Tower.ExprCount
