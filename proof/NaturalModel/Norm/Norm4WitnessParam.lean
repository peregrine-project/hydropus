import NaturalModel.Norm.Norm4Frag

/-!
# Witnesses of `NeqSteps` at a level context with a parameter

The hypotheses and conclusions of the four fields of `NeqSteps` at the level context `[u]`
(`LvCtx.ofNames [lpU]`): the field `levelFalse` of `NeqSteps` at `u + 1` against `u`; the field
`neInj` of `NeqSteps` at a variable of type `Sort u`; the field `otherConv` of `NeqSteps` at the
axiom `c : Type` against itself; the field `algoFalse` of `NeqSteps` at `Prop` against
`Prop → Prop`.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The level context `[u]`. -/
abbrev lpsU : LvCtx := .ofNames [lpU]

/-- The parameter `u` (Metalean). -/
abbrev pU : Level lpsU.ℓ := .param ⟨0, by simp [LvCtx.ofNames]⟩

/-- **Witness of the field `levelFalse` of `NeqSteps` at a parameter**: `u + 1` and `u` are compared `false`, and
their translations differ. -/
theorem levelFalse_witness_param :
    TrL lpsU (.succ (.param lpU)) = some (.succ pU) ∧ TrL lpsU (.param lpU) = some pU ∧
      ConLeche.Level.isEquiv (.succ (.param lpU)) (.param lpU) = some false ∧
      (.succ pU : Level lpsU.ℓ) ≠ pU := by
  refine ⟨by rw [trL_succ, trL_param]; rfl, trL_param lpU, ?_, fun h => ?_⟩
  · simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify]
    rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest]
  · have := congrArg (fun l : Level lpsU.ℓ => l.eval (fun _ => 0)) h
    simp at this

theorem varSortU_typed :
    (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort pU) : Ctx .nil lpsU.ℓ 0 1)] ⊢ .var 0 : .sort pU := by
  have hΓ1 : (Env.nil : Env .nil)[(Ctx.nil.snoc (.sort pU) : Ctx .nil lpsU.ℓ 0 1)] ⊢ ok :=
    .snoc .nil ⟨_, Defeq.sortDF⟩
  have hv := hΓ1.var (Fin.last 0)
  rw [Ctx.get_last] at hv
  simpa [Expr.wk, Expr.wkFrom_eq_subst, Expr.subst] using hv

/-- **Witness of the field `neInj` of `NeqSteps` at a parameter**: a variable of type `Sort u` against itself
(con-leche infers `Sort u`, not unit-like; `Sort u` is not a proposition). -/
theorem neInj_witness_param :
    let tys : Nat → CExpr := extendTys (fun _ => .bvar 0) 0 (.sort (.param lpU))
    let Γ1 : Ctx .nil lpsU.ℓ 0 1 := Ctx.nil.snoc (.sort pU)
    CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) lpsU Γ1 tys ∧
      FvTys tys 1 (.fvar 0 (.sort (.param lpU))) ∧
      TrX (CBinds.empty .nil) lpsU 1 1 (.fvar 0 (.sort (.param lpU))) (.var 0) ∧
      ConLeche.RulesG.Infer ConLeche.Env.empty .io 1 (.fvar 0 (.sort (.param lpU)))
        (.sort (.param lpU)) ∧
      ¬ ConLeche.RulesG.UnitLike ConLeche.Env.empty 1 (.sort (.param lpU)) ∧
      VarHead (.var 0 : Expr .nil lpsU.ℓ 1) ∧
      (Env.nil : Env .nil)[Γ1] ⊢ .var 0 ≡ .var 0 : .sort pU ∧
      ¬ (Env.nil : Env .nil)[Γ1] ⊢ (.sort pU : Expr .nil lpsU.ℓ 1) : .prop ∧
      ∃ v : Fin 1, (.var 0 : Expr .nil lpsU.ℓ 1) = .var v ∧ (.var 0 : Expr .nil lpsU.ℓ 1) = .var v := by
  intro tys Γ1
  have hΓ1 : (Env.nil : Env .nil)[Γ1] ⊢ ok := .snoc .nil ⟨_, Defeq.sortDF⟩
  have hc1 : CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) lpsU Γ1 tys :=
    ctxOK_nil.snoc (.sort le_rfl (trL_param lpU)) trivial ⟨_, Defeq.sortDF⟩
  refine ⟨hc1, ⟨by omega, rfl⟩, .fvar (by omega) le_rfl, .fvar (by omega), not_unitLike_sort,
    trivial, varSortU_typed, fun h => ?_, ⟨0, rfl, rfl⟩⟩
  have h1 := conv_sort_inj .nil hΓ1 (Defeq.sort_inv h)
  exact Level.succ_ne_zero _ h1.symm

/-- **Witness of the field `otherConv` of `NeqSteps` at a parameter**: the axiom `c : Type` against itself over
`[c : Type]` at the level context `[u]`. -/
theorem otherConv_witness_param :
    EnvCorr axEnv bindsAx lpsU envAx ∧
    ConLeche.whnf .verified false envAx 0 (.const cvAx.name List.nil) =
      .ok (.const cvAx.name List.nil) ∧
    ∃ x : Expr ((Sigs.nil).snoc (.const .axiom 0)) lpsU.ℓ 0,
      BridgePair axEnv bindsAx lpsU (.nil : Ctx _ lpsU.ℓ 0 0)
        (fun _ => .bvar 0) (.const cvAx.name List.nil) (.const cvAx.name List.nil) x x
        (.sort (.succ .zero)) ∧
      axEnv[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢ x ≡ x : .sort (.succ .zero) ∧
      ¬ axEnv[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢ (.sort (.succ .zero) : Expr _ lpsU.ℓ 0) : .prop ∧
      ¬ (SortOrPi (.const cvAx.name List.nil) ∧ SortOrPi (.const cvAx.name List.nil)) ∧
      ¬ (FvarSpine (.const cvAx.name List.nil) ∧ FvarSpine (.const cvAx.name List.nil)) ∧
      ¬ IsLam (.const cvAx.name List.nil) ∧ ¬ IsLam (.const cvAx.name List.nil) ∧
      ConLeche.RulesG.DefEq envAx 0 (.const cvAx.name List.nil) (.const cvAx.name List.nil) := by
  have hE : EnvWF axEnv := .snoc .nil (.axiom ⟨_, Defeq.sortDF⟩)
  have htr : TrX bindsAx lpsU 0 0 (.const cvAx.name List.nil) _ := .const le_rfl rfl rfl
  have hty : ∀ ls : Fin 0 → Level lpsU.ℓ, axEnv[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢
      (Expr.const Head.here ls : Expr _ lpsU.ℓ 0).wkClosed : .sort (.succ .zero) :=
    fun _ => Defeq.constDF (Defeq.sortDF (l := .succ .zero))
  refine ⟨envCorr_ax _, whnf_constAx 0, _, ⟨ctxOK_nil, trivial, trivial, htr, htr, hty _, hty _⟩,
    hty _, fun h => ?_, fun h => h.1, fun h => h.1, fun h => h, fun h => h, .refl⟩
  have h1 := conv_sort_inj hE .nil (Defeq.sort_inv h)
  exact Level.succ_ne_zero _ h1.symm

/-- **Witness of the field `algoFalse` of `NeqSteps` at a parameter**: `Prop` and `Prop → Prop` at the level
context `[u]`, with the `false` run and its refutation derivation (`algoFalse_witness` at closed
levels). -/
theorem algoFalse_witness_param :
    BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) lpsU
        (.nil : Ctx .nil lpsU.ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) propToPropC
        (.sort .zero) (.forallE (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) ∧
      ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
        .ok false ∧
      AlgNeq ConLeche.Env.empty 0 (.sort .zero) propToPropC := by
  have htr : TrX (CBinds.empty .nil) lpsU 0 0 propToPropC (.forallE (.sort .zero) (.sort .zero)) :=
    .forallE (.sort le_rfl rfl) (.sort (by omega) rfl)
  have hsz : TrX (CBinds.empty .nil) lpsU 0 0 (.sort .zero) (.sort .zero) := .sort le_rfl rfl
  have e : (Level.imax (.succ .zero) (.succ .zero) : Level lpsU.ℓ) = .succ .zero :=
    Level.ext fun ν => by simp
  have hty : (Env.nil : Env .nil)[(.nil : Ctx .nil lpsU.ℓ 0 0)] ⊢
      (.forallE (.sort .zero) (.sort .zero) : Expr .nil lpsU.ℓ 0) : .sort (.succ .zero) := by
    have h : (Env.nil : Env .nil)[(.nil : Ctx .nil lpsU.ℓ 0 0)] ⊢
        (.forallE (.sort .zero) (.sort .zero) : Expr .nil lpsU.ℓ 0) :
          .sort (.imax (.succ .zero) (.succ .zero)) :=
      .forallEDF Defeq.sortDF Defeq.sortDF Defeq.sortDF
    rw [e] at h
    exact h
  exact ⟨⟨ctxOK_nil, hsz.fvTys_zero _ 0, htr.fvTys_zero _ 0, hsz, htr, Defeq.sortDF, hty⟩,
    algoFalse_witness.2⟩

end NaturalModel.Norm
