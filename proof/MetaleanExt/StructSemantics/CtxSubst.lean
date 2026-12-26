module

public import MetaleanExt.StructSemantics.Soundness
public import MetaleanExt.StructSemantics.LevelInst

/-!
# Valuations from substitutions

`ctxVal_subst`: the values of the images of a typed substitution `σ : Γ → Δ` form a valuation of
`Δ` when each image is a member of the value of its type; `ctxVal_instLevel`: valuations of an
instantiated context are the valuations of the context at the composite level valuation.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat}

theorem wk_subst_eq {m n : Nat} (σ : Subst ζ ℓ (m + 1) n) (e : Expr ζ ℓ m) :
    e.wk.subst σ = e.subst fun v => σ v.castSucc := by
  have hext : σ = Subst.extend (fun v => σ v.castSucc) (σ (Fin.last _)) := by
    funext v
    cases v using Fin.lastCases <;> simp [Subst.extend]
  conv_lhs => rw [hext]
  exact Expr.wk_subst_extend _ _ _

/-- **Valuations from a typed substitution.** -/
theorem ctxVal_subst (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (γ : Fin n → M.Obj) :
    ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m} (σ : Subst ζ ℓ m n), E[Δ] ⊢ ok → E[Γ] ⊢ σ ⊣ Δ →
      (∀ v, M.Mem (den E M H ν Γ (σ v) γ) (M.decode (den E M H ν Γ ((Δ.get v).subst σ) γ))) →
      CtxVal E M H ν Δ (fun v => den E M H ν Γ (σ v) γ)
  | 0, .nil, _, _, _, _ => trivial
  | _ + 1, .snoc Δ t, σ, .snoc hΔ ⟨_, ht⟩, hσ, hmem => by
    have hσ' : E[Γ] ⊢ (fun v => σ v.castSucc) ⊣ Δ := fun v => by
      have := hσ v.castSucc
      rwa [Ctx.get_castSucc, wk_subst_eq] at this
    refine ⟨ctxVal_subst hE hΓ γ _ hΔ hσ' fun v => ?_, ?_⟩
    · have := hmem v.castSucc
      rwa [Ctx.get_castSucc, wk_subst_eq] at this
    · have hl := hmem (Fin.last _)
      rw [Ctx.get_last, wk_subst_eq, den_subst hE hΔ hΓ hσ' ht γ] at hl
      exact hl

/-- **Valuations of an instantiated context.** -/
theorem ctxVal_instLevel (hE : EnvWF E) {ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    (ν : Param ℓ' → Nat) :
    ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m}, E[Δ] ⊢ ok → ∀ δ : Fin m → M.Obj,
      CtxVal E M H ν (Δ{ls}) δ ↔ CtxVal E M H (Level.eval ν ∘ ls) Δ δ
  | 0, .nil, _, _ => Iff.rfl
  | _ + 1, .snoc Δ t, .snoc hΔ ⟨_, ht⟩, δ => by
    change CtxVal E M H ν (Δ{ls}.snoc t{ls}) δ ↔ _
    simp only [CtxVal]
    rw [ctxVal_instLevel hE ls ν hΔ, den_instLevel M H ls ν hE hΔ ht]

end Metalean.StructSemantics
