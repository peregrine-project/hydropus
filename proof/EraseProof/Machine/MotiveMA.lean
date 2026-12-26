import EraseProof.Machine.EvalShortMA

/-!
# Constant spines have no head β-step

`noHead_spine`: a constant applied to arguments is no application with a λ at its head. For such
terms the head-β motive `SimMH` (`Iota/MR/MotiveMA.lean`) follows from the plain motive `SimM`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lps : List Name} {lenv : GlobalDeclarations}

/-- The head-β motive: every head-β reduct of `e` evaluates to `v` and satisfies `SimM`. -/
def SimMH (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (e v : Lean.Expr) : Prop :=
  ∀ X, HeadBetaA σ (SrcConv E B lps) e X →
    SrcEvalMA σ (SrcConv E B lps) X v ∧ SimM E B lps σ lenv X v

/-- `SimMH` gives the premise of `simM_casesIotaFieldsA`. -/
theorem simMH_ihb {e v : Lean.Expr} (h : SimMH E B lps σ lenv e v) :
    ∀ X, HeadBetaA σ (SrcConv E B lps) e X → SimM E B lps σ lenv X v :=
  fun X hX => (h X hX).2

/-- `SimMH` gives `SimM` at the term itself. -/
theorem simM_of_simMH {e v : Lean.Expr} (h : SimMH E B lps σ lenv e v) : SimM E B lps σ lenv e v :=
  (h e .refl).2

/-- **A term without a head β-step**: `SimMH` from its evaluation and `SimM`. -/
theorem simMH_of_noHead {e v : Lean.Expr}
    (hne : ∀ f a, e = .app f a → ∀ n A b bi, e.getAppFn ≠ .lam n A b bi)
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) (h : SimM E B lps σ lenv e v) :
    SimMH E B lps σ lenv e v := by
  intro X hX
  obtain rfl := hX.eq_of_head hne
  exact ⟨hev, h⟩

/-- A constant spine has no head β-step. -/
theorem noHead_spine {c : Name} {us : List Level} {as : List Lean.Expr} :
    ∀ f a, mkAppN (.const c us) as.toArray = .app f a → ∀ n A b bi,
      (mkAppN (.const c us) as.toArray).getAppFn ≠ .lam n A b bi := by
  intro _ _ _ n A b bi h
  rw [SrcDefeq.getAppFn_mkAppN_const] at h
  cases h

end EraseProof.Machine
