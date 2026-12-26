import CLAccept.Carve.Kit
import CLAccept.Carve.MathlibBase

/-!
# The full-grade premise `WPT` under the formers

The inversions of `WPT` (`Statement.lean`) that the full-grade rules use, each by cases: a term
without projections has subterms without projections, a typed translation has typed subterms
(Metalean's `app_inv`, `lam_inv`, `forallE_ty_inv`, `letE_inv`), and the former clauses give
their premises. At a projection `WPT` gives the typing of the projection term
(`IsStructure.projTerm_hasType`), so the full-grade projection rule reduces to the io grade
(`WPT.proj_typed`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head Expr Defeq TypeEq IsType)

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}

namespace WPT

variable {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d}

theorem app_inv {f a : CExpr} {f' a' : Expr ζ lps.ℓ d}
    (h : WPT E B lps Γ (.app f a) (.app f' a')) :
    WPT E B lps Γ f f' ∧ WPT E B lps Γ a a' := by
  cases h with
  | noProj h => exact ⟨.noProj h.1, .noProj h.2⟩
  | typed h =>
    obtain ⟨t₁, t', hf, ha, -⟩ := h.app_inv
    exact ⟨.typed hf, .typed ha⟩
  | app h₁ h₂ => exact ⟨h₁, h₂⟩

theorem lam_inv (hΓ : E[Γ] ⊢ ok) {A b : CExpr} {A' : Expr ζ lps.ℓ d}
    {b' : Expr ζ lps.ℓ (d + 1)} (h : WPT E B lps Γ (.lam A b) (.lam A' b')) :
    WPT E B lps Γ A A' ∧ WPT E B lps (Γ.snoc A') (b.instantiate1 (.fvar d A)) b' := by
  cases h with
  | noProj h =>
    exact ⟨.noProj h.1, .noProj (noProj_instantiate1 (a := .fvar d A) trivial h.2)⟩
  | typed h =>
    obtain ⟨t', -, hb, hXt⟩ := h.lam_inv
    obtain ⟨k, hk⟩ := hXt.right
    obtain ⟨l₁, l₂, hA, -, -⟩ := hk.forallE_ty_inv
    exact ⟨.typed hA, .typed hb⟩
  | lam h₁ h₂ => exact ⟨h₁, h₂⟩

theorem forallE_inv {A b : CExpr} {A' : Expr ζ lps.ℓ d}
    {b' : Expr ζ lps.ℓ (d + 1)} (h : WPT E B lps Γ (.forallE A b) (.forallE A' b')) :
    WPT E B lps Γ A A' ∧ WPT E B lps (Γ.snoc A') (b.instantiate1 (.fvar d A)) b' := by
  cases h with
  | noProj h =>
    exact ⟨.noProj h.1, .noProj (noProj_instantiate1 (a := .fvar d A) trivial h.2)⟩
  | typed h =>
    obtain ⟨l₁, l₂, hA, hb, -⟩ := h.forallE_ty_inv
    exact ⟨.typed hA, .typed hb⟩
  | forallE h₁ h₂ => exact ⟨h₁, h₂⟩

theorem letE_inv (hΓ : E[Γ] ⊢ ok) {T v b : CExpr} {T' v' : Expr ζ lps.ℓ d}
    {w : Expr ζ lps.ℓ (d + 1)} (h : WPT E B lps Γ (.letE T v b) (.letE T' v' w)) :
    WPT E B lps Γ T T' ∧ WPT E B lps Γ v v' ∧ WPT E B lps Γ (b.instantiate1 v) (w.inst v') := by
  cases h with
  | noProj h =>
    exact ⟨.noProj h.1, .noProj h.2.1, .noProj (noProj_instantiate1 h.2.1 h.2.2)⟩
  | typed h =>
    obtain ⟨r, ⟨k, hT⟩, hv, hr, -⟩ := h.letE_inv
    exact ⟨.typed hT, .typed hv, .typed hr⟩
  | letE h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩

/-- **At a projection `WPT` is typing.** -/
theorem proj_typed (hE : Metalean.EnvWF E) (hPB : ProjB E B) (hΓ : E[Γ] ⊢ ok) {S : CName}
    {i : Nat} {e : CExpr} {x : Expr ζ lps.ℓ d} (h : WPT E B lps Γ (.proj S i e) x) :
    ∃ X, E[Γ] ⊢ x : X := by
  cases h with
  | noProj h => exact h.elim
  | typed h => exact ⟨_, h⟩
  | @proj _ _ _ _ _ hd ls ps is m hi hB hm =>
    obtain ⟨ι, η, I, s, c, hst⟩ := hd
    have hI : (E.get η).block = I := hPB hB
    subst hI
    obtain ⟨k, hk⟩ := hm.regular
    obtain ⟨hps, -⟩ := Defeq.ind_typed hE hk
    rw [hst.indices_eq is] at hm
    exact ⟨_, hst.projTerm_hasType (hE.entryWF η).block ⟨i, hi⟩ hΓ hps hm⟩

end WPT

/-- A typed translation's list of arguments has `WPT`. -/
theorem WPT.forall₂_typed {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} :
    ∀ {as : List CExpr} {xs : List (Expr ζ lps.ℓ d)}, as.length = xs.length →
      (∀ x ∈ xs, ∃ X, E[Γ] ⊢ x : X) → List.Forall₂ (WPT E B lps Γ) as xs
  | [], [], _, _ => .nil
  | _ :: _, x :: _, hl, h => by
    obtain ⟨X, hX⟩ := h x (List.mem_cons_self ..)
    exact .cons (.typed hX) (WPT.forall₂_typed (by simpa using hl)
      fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A list of terms without projections has `WPT` at any translations. -/
theorem WPT.forall₂_noProj {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {R : CExpr → Expr ζ lps.ℓ d → Prop} :
    ∀ {as : List CExpr} {xs : List (Expr ζ lps.ℓ d)}, List.Forall₂ R as xs →
      (∀ a ∈ as, NoProj a) → List.Forall₂ (WPT E B lps Γ) as xs
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ h, hnp =>
    .cons (.noProj (hnp _ (List.mem_cons_self ..)))
      (WPT.forall₂_noProj h fun a ha => hnp a (List.mem_cons_of_mem _ ha))

end CLAccept
