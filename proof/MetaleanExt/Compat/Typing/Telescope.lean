/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Telescope
public import Metalean.Typing.Inversion
public import Metalean.Syntax.Substitution

/-!
`SubstWF.append` of the earlier `Typing/Telescope.lean`, with its earlier proof.
-/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ Γ₁ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {Γ₂ : Ctx ζ ℓ 0 m} {P : Level ℓ → Prop}

theorem SubstWF.append {a b k : Nat} {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b}
    {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b} {xs : Fin k → Expr ζ ℓ b} :
    E[Γ] ⊢ σ ⊣ Γ₀ →
    (∀ p, E[Γ] ⊢ xs p :
      (Δ.entry (by omega) (by omega)).subst
        (Fin.append σ fun previous : Fin p.val =>
          xs (previous.castLE p.isLt.le))) →
    E[Γ] ⊢ Fin.append σ xs ⊣ Γ₀ ++ Δ := by
  intro hσ hxs
  induction Δ using Tele.addInduction with
  | nil => simpa using hσ
  | snoc k Δ t ih =>
    have hprefix (p : Fin k) : E[Γ] ⊢ xs p.castSucc :
      (Ctx.entry Δ (by omega) (by omega)).subst
        (Fin.append σ fun previous : Fin p.val =>
          xs (previous.castLE p.castSucc.isLt.le)) := by
      simpa using hxs p.castSucc
    have hlast := hxs (Fin.last k)
    simpa [Subst.extend, ← Fin.append_snoc,
      show Fin.snoc (fun previous : Fin k => xs (previous.castLE (Nat.le_succ k))) (xs (Fin.last k)) = xs from Fin.snoc_init_self xs] using
      (show E[Γ] ⊢ _ ⊣ _ from (ih hprefix).extend hlast)

namespace SubstEq

variable {σ₁ σ₂ σ₃ : Subst ζ ℓ n m}

end SubstEq

section

variable {p : Nat} {Γ₃ : Ctx ζ ℓ 0 p}

end

section PiProp

variable {Γ : Ctx ζ ℓ 0 n}

/-- A `Π` over a well-formed telescope into a proposition is a proposition (the earlier tree's
`Ctx.pi_prop`, `Metalean/Typing/ProofFields.lean`). Literature counterpart: the impredicativity
of `Prop` (the rule `imax u 0 = 0`). -/
theorem Ctx.pi_prop {k : Nat} (Θ : Ctx ζ ℓ n k) {p : Expr ζ ℓ k} :
    E[Γ ++ Θ] ⊢ ok →
    E[Γ ++ Θ] ⊢ p : .prop →
    E[Γ] ⊢ Θ.pi p : .prop := by
  intro hΓΘ hp
  induction Θ with
  | nil => exact hp
  | snoc Θ t ih =>
    have .snoc hΓΘ ⟨u, ht⟩ := hΓΘ
    have h := ht.forallEDF hp hp
    rw [Level.imax_zero] at h
    exact ih hΓΘ h

end PiProp

end Metalean
