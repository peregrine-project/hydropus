import CLAccept.Carve.Rules.Red
import CLAccept.Carve.Levels
import CLAccept.Carve.MathlibBase

/-!
# Η and the shape of functions in Metalean

Function extensionality for typed functions from Metalean's `eta` and `lamDF`
(`Defeq.eta_ext`); the application of a weakened function to the new variable
(`Defeq.app_wk_var`); a function whose codomain is a proposition is a proof (`isProof_of_pi`).
These are the Metalean facts behind con-leche's `DefEq.eta`, `DefEqExpand.step`, `UnitLike.pi`
and the proof cases of the congruences.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)

variable {ζ : Sigs} {E : Env ζ} {lps : LvCtx}

/-- `x.wk` applied to the new variable, in the context extended by the domain. -/
theorem Defeq.app_wk_var {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {D : Expr ζ lps.ℓ n} {Bd : Expr ζ lps.ℓ (n + 1)} {x y : Expr ζ lps.ℓ n}
    (hxy : E[Γ] ⊢ x ≡ y : .forallE D Bd) :
    E[Γ.snoc D] ⊢ .app x.wk (.var (Fin.last n)) ≡ .app y.wk (.var (Fin.last n)) : Bd := by
  obtain ⟨k, hk⟩ := hxy.regular
  obtain ⟨l₁, l₂, hD, hBd, -⟩ := hk.forallE_ty_inv
  have hΓt : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨l₁, hD⟩
  have hvar : E[Γ.snoc D] ⊢ .var (Fin.last n) : D.wk := by
    have hvar := hΓt.var (Fin.last n)
    rwa [Metalean.Ctx.get_last] at hvar
  have htw : E[Γ.snoc D] ⊢ D.wk : .sort l₁ := hD.wk D
  have htwk' : E[(Γ.snoc D).snoc D.wk] ⊢ Bd.wkFrom n : .sort l₂ :=
    hBd.wkFrom Γ #t[D] D
  have hew : E[Γ.snoc D] ⊢ x.wk ≡ y.wk : .forallE D.wk (Bd.wkFrom n) := by
    have := hxy.wk D
    simpa [Expr.wk] using this
  have he' := Defeq.appDF htw htwk' hew hvar
    (by rw [Expr.inst_wkFrom_last]; exact hBd)
  rwa [Expr.inst_wkFrom_last] at he'

/-- Function extensionality: two functions are equal when their applications to a fresh
variable are. -/
theorem Defeq.eta_ext {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    {D : Expr ζ lps.ℓ n} {Bd : Expr ζ lps.ℓ (n + 1)} {x y : Expr ζ lps.ℓ n}
    (hx : E[Γ] ⊢ x : .forallE D Bd) (hy : E[Γ] ⊢ y : .forallE D Bd)
    (h : E[Γ.snoc D] ⊢ .app x.wk (.var (Fin.last n)) ≡ .app y.wk (.var (Fin.last n)) : Bd) :
    E[Γ] ⊢ x ≡ y : .forallE D Bd := by
  obtain ⟨k, hk⟩ := hx.regular
  obtain ⟨l₁, l₂, hD, hBd, -⟩ := hk.forallE_ty_inv
  have htw : E[Γ.snoc D] ⊢ D.wk : .sort l₁ := hD.wk D
  have hxw : E[Γ.snoc D] ⊢ x.wk : .forallE D.wk (Bd.wkFrom n) := by
    have := hx.wk D; simpa [Expr.wk] using this
  have hyw : E[Γ.snoc D] ⊢ y.wk : .forallE D.wk (Bd.wkFrom n) := by
    have := hy.wk D; simpa [Expr.wk] using this
  have ex : E[Γ] ⊢ .lam D (.app x.wk (.var (Fin.last n))) ≡ x : .forallE D Bd :=
    Defeq.eta hD hBd htw hxw hx
  have ey : E[Γ] ⊢ .lam D (.app y.wk (.var (Fin.last n))) ≡ y : .forallE D Bd :=
    Defeq.eta hD hBd htw hyw hy
  have hl : E[Γ] ⊢ .lam D (.app x.wk (.var (Fin.last n))) ≡
      .lam D (.app y.wk (.var (Fin.last n))) : .forallE D Bd :=
    Defeq.lamDF hD hBd hBd h h
  exact ex.symm.trans (hl.trans ey)

/-- A function into propositions is a proof. -/
theorem isProof_of_pi {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    {D : Expr ζ lps.ℓ n} {Bd : Expr ζ lps.ℓ (n + 1)} {x : Expr ζ lps.ℓ n}
    (hx : E[Γ] ⊢ x : .forallE D Bd) (hBd : E[Γ.snoc D] ⊢ Bd : .prop) :
    IsProof E lps Γ x := by
  obtain ⟨k, hk⟩ := hx.regular
  obtain ⟨l₁, l₂, hD, -, -⟩ := hk.forallE_ty_inv
  refine ⟨_, hx, ?_⟩
  have := Defeq.forallEDF hD hBd hBd
  rwa [Metalean.Level.imax_zero] at this

/-- The codomain of a proposition that is a Π type is a proposition. -/
theorem pi_prop_cod (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {D : Expr ζ lps.ℓ n} {Bd : Expr ζ lps.ℓ (n + 1)}
    (h : E[Γ] ⊢ .forallE D Bd : .prop) : E[Γ.snoc D] ⊢ Bd : .prop := by
  obtain ⟨l₁, l₂, hD, hBd, hT⟩ := h.forallE_ty_inv
  have h0 : (Metalean.Level.zero : Metalean.Level lps.ℓ) = l₁.imax l₂ :=
    TypeEq.sort_inj hE hΓ hT
  have hl₂ : l₂ = .zero := Metalean.Level.ext fun ν => by
    have h1 := congrArg (Metalean.Level.eval ν) h0
    simp only [Metalean.Level.eval_zero, Metalean.Level.eval_imax, Nat.imax] at h1
    simp only [Metalean.Level.eval_zero]
    by_cases hz : Metalean.Level.eval ν l₂ = 0
    · exact hz
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)] at h1
      have h2 : Metalean.Level.eval ν l₂ ≤ Nat.max (Metalean.Level.eval ν l₁)
          (Metalean.Level.eval ν l₂) := Nat.le_max_right _ _
      rw [← h1] at h2; omega
  subst hl₂; exact hBd

end CLAccept
