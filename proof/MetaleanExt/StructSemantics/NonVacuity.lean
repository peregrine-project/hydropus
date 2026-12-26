module

public import MetaleanExt.StructSemantics.IndIndep

/-!
# Non-vacuity

All hypotheses of the interpretation of blocks are discharged: `structInterp κ hm hi` is the
interpretation of inductive blocks in the model of a tower, with the rules of blocks proved
(`caseRule`, `BlockOK.sound_etaStruct`, `BlockOK.sound_iota`, `recIndep`). With it:

* `models_bare`: a model of the bare environment, and `soundness_bare`;
* `models_of_extension`: a model of every well-formed axiom-free environment (an extension of the
  bare environment), and `soundness_of_extension`;
* `models_of_classical_extension`: a model of every well-formed extension of `ClassicalEnv.E`
  without further axioms.

The only hypothesis is the tower of inaccessibles.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The rules of blocks in the model of a tower. -/
theorem structBlockRules : BlockRules (towerSmallI κ hm hi) (recrVal (towerSmallI κ hm hi)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

/-- **The interpretation of inductive blocks in the model of a tower**, no open hypothesis. -/
noncomputable def structInterp : IndInterp (towerModel κ hm hi) :=
  blockInterp (towerSmallI κ hm hi) (recrVal _) (structBlockRules κ hm hi)

theorem structInterp_classical : ClassicalInterp (structInterp κ hm hi) :=
  blockInterp_classical _ _ (structBlockRules κ hm hi)

/-- A model of the bare environment. -/
theorem models_bare :
    Models (towerQuot κ hm hi) (structInterp κ hm hi) E₀ (HeadSem.trivial .nil _) := .nil

/-- **Soundness for the bare environment.** -/
theorem soundness_bare {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx .nil ℓ 0 n}
    {e₁ e₂ t : Expr .nil ℓ n} (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E₀[Γ] ⊢ ok) (γ : Fin n → _)
    (hγ : CtxVal E₀ (towerModel κ hm hi) (HeadSem.trivial .nil _) ν Γ γ) :
    den E₀ (towerModel κ hm hi) (HeadSem.trivial .nil _) ν Γ e₁ γ =
        den E₀ (towerModel κ hm hi) (HeadSem.trivial .nil _) ν Γ e₂ γ ∧
      (towerModel κ hm hi).Mem (den E₀ (towerModel κ hm hi) (HeadSem.trivial .nil _) ν Γ e₁ γ)
        ((towerModel κ hm hi).decode (den E₀ (towerModel κ hm hi) (HeadSem.trivial .nil _) ν Γ t γ)) :=
  (models_bare κ hm hi).soundness envWF_nil ν h hΓ γ hγ

/-- **A model of every well-formed axiom-free environment.** -/
theorem models_of_extension {ζ : Sigs} {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models (towerQuot κ hm hi) (structInterp κ hm hi) E H :=
  (models_bare κ hm hi).extend pre hax hE

/-- **Soundness for every well-formed axiom-free environment.** -/
theorem soundness_of_extension {ζ : Sigs} {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H : HeadSem ζ (towerModel κ hm hi), ∀ {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat}
      {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}, E[Γ] ⊢ e₁ ≡ e₂ : t → E[Γ] ⊢ ok →
      ∀ γ, CtxVal E (towerModel κ hm hi) H ν Γ γ →
        den E (towerModel κ hm hi) H ν Γ e₁ γ = den E (towerModel κ hm hi) H ν Γ e₂ γ ∧
        (towerModel κ hm hi).Mem (den E (towerModel κ hm hi) H ν Γ e₁ γ)
          ((towerModel κ hm hi).decode (den E (towerModel κ hm hi) H ν Γ t γ)) := by
  obtain ⟨H, hM⟩ := models_of_extension κ hm hi pre hax hE
  exact ⟨H, fun ν _ _ _ _ _ h hΓ γ hγ => hM.soundness hE ν h hΓ γ hγ⟩

/-- **A model of every well-formed extension of `ClassicalEnv.E` without further axioms.** -/
theorem models_of_classical_extension {ζ : Sigs} {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models (towerQuot κ hm hi) (structInterp κ hm hi) E H := by
  obtain ⟨H₀, hM⟩ := classical_model (Q := towerQuot κ hm hi) (structInterp_classical κ hm hi)
  exact hM.extend pre hax hE

open ClassicalEnv in
/-- **A model of the built-in axiom-free environment** (`Eq`, an indexed family with large
elimination, quotients, `Iff`, `Nonempty`), no hypothesis besides the tower. -/
theorem models_builtin :
    ∃ H, Models (towerQuot κ hm hi) (structInterp κ hm hi) env₄ H :=
  ⟨_, ((((Models.nil).ind (I := Eq.block)).quot).ind (I := Iff.block)).ind (I := Nonempty.block)⟩

/-- **A model of `ClassicalEnv.E`** (the built-in environment with the axioms `Quot.sound`,
`propext`, `Classical.choice`), no hypothesis besides the tower. -/
theorem models_classical :
    ∃ H, Models (towerQuot κ hm hi) (structInterp κ hm hi) ClassicalEnv.E H :=
  classical_model (structInterp_classical κ hm hi)

end Metalean.StructSemantics
