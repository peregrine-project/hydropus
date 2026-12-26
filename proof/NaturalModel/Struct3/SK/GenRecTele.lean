import NaturalModel.Struct3.AppTeleDep
import NaturalModel.Struct3.SK.GenRecRel

/-!
# Telescopes for the case of a constructor with recursive fields

* `pi_typed_ne`: the `Π` over a telescope of a type of nonzero level is a type of nonzero level;
* `relTeleC_ofTypes`: computations realising each entry of a telescope of types over a fixed
  context (`Ctx.ofTypes`, the form of the recursive fields and of the induction hypotheses in
  Metalean's case telescope) realise its valuation entry by entry (`RelTeleC`).
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams)

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}

/-- **The `Π` over a telescope of a type of nonzero level has nonzero level.** -/
theorem pi_typed_ne {ℓ n : Nat} {ν : Param ℓ → Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ : Ctx ζ ℓ n m} {e : Expr ζ ℓ m} {l : Level ℓ},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν ≠ 0 →
      ∃ l₁ : Level ℓ, E[Γ] ⊢ Δ.pi e : .sort l₁ ∧ l₁.eval ν ≠ 0 := by
  intro m Δ
  induction Δ with
  | nil => intro e l _ he hl; exact ⟨l, he, hl⟩
  | snoc Δ t ih =>
    intro e l hΓΔ he hl
    have .snoc hΓΔ ⟨l₁, ht⟩ := hΓΔ
    refine ih hΓΔ (.forallEDF ht he he) ?_
    simp only [Level.eval_imax]
    exact ModelCore.imax_ne_zero hl

variable {ρ : RParams} {S : AsmStruct M (kleene.{w} ρ)}

/-- **Computations realising the entries of a telescope of types** over a fixed context. -/
theorem relTeleC_ofTypes (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (γ : Fin n → M.Obj) :
    ∀ {k : Nat} (ts : Fin k → Expr ζ 0 n), (∀ i, ∃ l, E[Γ] ⊢ ts i : .sort l) →
      ∀ (tv : Fin k → M.Obj) (ws : Fin k → LBTerm),
      (∀ i, CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (ts i) γ)) (tv i)) (ws i)) →
      RelTeleC E M H ρ S Γ γ k (Ctx.ofTypes ts) tv ws
  | 0, _, _, tv, ws, _ => RelTeleC.nil tv ws
  | k + 1, ts, hts, tv, ws, h => by
    have hih := relTeleC_ofTypes hE hΓ γ (fun i => ts i.castSucc) (fun i => hts i.castSucc)
      (Fin.init tv) (Fin.init ws) (fun i => h i.castSucc)
    have hX : E[Γ ++ Ctx.ofTypes fun i => ts i.castSucc] ⊢ ok :=
      TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun i =>
        ⟨(hts i.castSucc).choose, trivial, (hts i.castSucc).choose_spec⟩) hΓ
    obtain ⟨l, hl⟩ := hts (Fin.last k)
    have hw := den_wkN (M := M) (H := H) (ν := ν0) hE hl γ _ hX (Fin.init tv)
    refine RelTeleC.snoc hih ?_
    erw [hw]
    exact h (Fin.last k)

/-- A telescope of length `0` is empty. -/
theorem ctx_zero {ℓ a : Nat} (Δ : Ctx ζ ℓ a (a + 0)) : Δ = .nil :=
  eq_of_heq (Tele.heq_nil Δ le_rfl)

/-- A valuation of a context extended by a telescope of length `0`. -/
theorem ctxVal_append_zero {ℓ a : Nat} {ν : Param ℓ → Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a (a + 0))
    (δ : Fin a → M.Obj) (tv : Fin 0 → M.Obj) :
    CtxVal E M H ν (Γ ++ Δ) (Fin.append δ tv) ↔ CtxVal E M H ν Γ δ := by
  obtain rfl := ctx_zero Δ
  rw [fin_append_zero]
  rfl

/-- **A valuation realised entry by entry is a valuation.** -/
theorem ctxVal_of_relTeleC {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) {k : Nat} {Δ : Ctx ζ 0 n (n + k)} {tv : Fin k → M.Obj}
    {ws : Fin k → LBTerm} (hR : RelTeleC E M H ρ S Γ γ k Δ tv ws) :
    CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ tv) := by
  induction hR with
  | nil tv ws => rw [fin_append_zero]; exact hγ
  | @snoc k Δ A tv ws _ hc ih =>
    rw [fin_append_init_snoc]
    obtain ⟨w, hw⟩ := hc.1
    refine ⟨by rw [Fin.init_snoc]; exact ih, ?_⟩
    change M.Mem (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k))
      (Fin.last _)) (M.decode (den E M H ν0 (Γ ++ Δ) A (Fin.init (Fin.snoc (α := fun _ => M.Obj)
        (Fin.append γ (Fin.init tv)) (tv (Fin.last k))))))
    rw [Fin.init_snoc, Fin.snoc_last (α := fun _ => M.Obj)]
    exact S.relO_mem (hc.2 w hw).2

end NaturalModel.Struct3.SK
