import NaturalModel.Struct3.AppTele

/-!
# Realizers of a `Π` over a dependent telescope, applied to realizers

`RelTele Γ γ k Δ tv ws`: `ws i` realises `tv i` at the value of the `i`-th entry of `Δ` at the
valuation `γ` extended by the earlier `tv`. `comp_appTele`: if `W` computes a realizer of
`Δ.pi e` (`e` of nonzero level), then `W ws₀ ⋯ ws_{k-1}` (`appWs`) computes a realizer of `e` at
the extended valuation, of the value applied to `tv`. The generalisation of `comp_appWsND` to
telescopes whose entries depend on the earlier ones.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

variable (E M H ρ S) in
/-- Realizers of a valuation of a telescope, entry by entry. -/
inductive RelTele {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj) :
    (k : Nat) → Ctx ζ 0 n (n + k) → (Fin k → M.Obj) → (Fin k → LBTerm) → Prop
  | nil (tv : Fin 0 → M.Obj) (ws : Fin 0 → LBTerm) : RelTele Γ γ 0 .nil tv ws
  | snoc {k : Nat} {Δ : Ctx ζ 0 n (n + k)} {A : Expr ζ 0 (n + k)} {tv : Fin (k + 1) → M.Obj}
      {ws : Fin (k + 1) → LBTerm} :
      RelTele Γ γ k Δ (Fin.init tv) (Fin.init ws) → Val ρ (ws (Fin.last k)) →
      S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) A (Fin.append γ (Fin.init tv))))
        (tv (Fin.last k)) (ws (Fin.last k)) →
      RelTele Γ γ (k + 1) (Δ.snoc A) tv ws

/-- **A realizer of a `Π` over a telescope, applied to realizers of a valuation.** -/
theorem comp_appTele (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → M.Obj} {k : Nat} {Δ : Ctx ζ 0 n (n + k)} {tv : Fin k → M.Obj}
    {ws : Fin k → LBTerm} (hR : RelTele E M H ρ S Γ γ k Δ tv ws) :
    ∀ {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν0 ≠ 0 →
      CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ tv) →
      ∀ {F : M.Obj} {W : LBTerm},
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (Δ.pi e) γ)) F) W →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) e (Fin.append γ tv)))
        (appChain F tv)) (appWs k ws W) := by
  induction hR with
  | nil tv ws =>
    intro e l _ _ _ _ F W hW
    have h : Fin.append γ tv = γ := funext fun i => Fin.append_left γ tv i
    rw [h]
    exact hW
  | @snoc k Δ A tv ws hR' hv hr ih =>
    intro e l hΓΔ he hl hγ F W hW
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    obtain ⟨lA, ht⟩ : ∃ lA, E[Γ ++ Δ] ⊢ A : .sort lA := by
      cases hΓΔ with | snoc _ h => exact h
    have hsplit : Fin.append γ tv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv]
      exact Fin.append_snoc γ (Fin.init tv) (tv (Fin.last k))
    rw [hsplit] at hγ ⊢
    have hγ' : CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ (Fin.init tv)) := by
      have h := hγ.1; simp only [Fin.init_snoc] at h; exact h
    have hP' : E[Γ ++ Δ] ⊢ .forallE A e : .sort (.imax lA l) := .forallEDF ht he he
    have hl' : (Level.imax lA l).eval ν0 ≠ 0 := by
      simp only [Level.eval_imax, Nat.imax, hl, ↓reduceIte]
      show max _ _ ≠ 0
      omega
    have C := ih hΓΔ' hP' hl' hγ' hW
    show CompR ρ _ (.app (appWs k (Fin.init ws) W) (ws (Fin.last k)))
    exact compR_app ρ C.1 ⟨_, hv.1.1⟩ fun wf wa hwf hwa => by
      obtain rfl : wa = ws (Fin.last k) := NaturalModel.SetModel.Real.Ev.det hwa hv.1.1
      exact comp_app_val hE HS hΓΔ' ht he hl hγ' (C.2 wf hwf).2 hv hr

variable (E M H ρ S) in
/-- Computations realising a valuation of a telescope, entry by entry: `ws i` computes realizers
of `tv i` at the value of the `i`-th entry. -/
inductive RelTeleC {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj) :
    (k : Nat) → Ctx ζ 0 n (n + k) → (Fin k → M.Obj) → (Fin k → LBTerm) → Prop
  | nil (tv : Fin 0 → M.Obj) (ws : Fin 0 → LBTerm) : RelTeleC Γ γ 0 .nil tv ws
  | snoc {k : Nat} {Δ : Ctx ζ 0 n (n + k)} {A : Expr ζ 0 (n + k)} {tv : Fin (k + 1) → M.Obj}
      {ws : Fin (k + 1) → LBTerm} :
      RelTeleC Γ γ k Δ (Fin.init tv) (Fin.init ws) →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) A (Fin.append γ (Fin.init tv))))
        (tv (Fin.last k))) (ws (Fin.last k)) →
      RelTeleC Γ γ (k + 1) (Δ.snoc A) tv ws

/-- **A realizer of a `Π` over a telescope, applied to computations of realizers of a
valuation.** -/
theorem comp_appTeleC (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → M.Obj} {k : Nat} {Δ : Ctx ζ 0 n (n + k)} {tv : Fin k → M.Obj}
    {ws : Fin k → LBTerm} (hR : RelTeleC E M H ρ S Γ γ k Δ tv ws) :
    ∀ {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν0 ≠ 0 →
      CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ tv) →
      ∀ {F : M.Obj} {W : LBTerm},
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (Δ.pi e) γ)) F) W →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) e (Fin.append γ tv)))
        (appChain F tv)) (appWs k ws W) := by
  induction hR with
  | nil tv ws =>
    intro e l _ _ _ _ F W hW
    have h : Fin.append γ tv = γ := funext fun i => Fin.append_left γ tv i
    rw [h]
    exact hW
  | @snoc k Δ A tv ws hR' hc ih =>
    intro e l hΓΔ he hl hγ F W hW
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    obtain ⟨lA, ht⟩ : ∃ lA, E[Γ ++ Δ] ⊢ A : .sort lA := by
      cases hΓΔ with | snoc _ h => exact h
    have hsplit : Fin.append γ tv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k)) := by
      conv_lhs => rw [← Fin.snoc_init_self tv]
      exact Fin.append_snoc γ (Fin.init tv) (tv (Fin.last k))
    rw [hsplit] at hγ ⊢
    have hγ' : CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ (Fin.init tv)) := by
      have h := hγ.1; simp only [Fin.init_snoc] at h; exact h
    have hP' : E[Γ ++ Δ] ⊢ .forallE A e : .sort (.imax lA l) := .forallEDF ht he he
    have hl' : (Level.imax lA l).eval ν0 ≠ 0 := by
      simp only [Level.eval_imax, Nat.imax, hl, ↓reduceIte]
      show max _ _ ≠ 0
      omega
    have C := ih hΓΔ' hP' hl' hγ' hW
    show CompR ρ _ (.app (appWs k (Fin.init ws) W) (ws (Fin.last k)))
    exact compR_app ρ C.1 hc.1 fun wf wa hwf hwa => by
      obtain ⟨hva, hra⟩ := hc.2 wa hwa
      exact comp_app_val hE HS hΓΔ' ht he hl hγ' (C.2 wf hwf).2 hva hra

end NaturalModel.Struct3
