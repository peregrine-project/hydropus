import NaturalModel.Norm.Norm4LevelImax

/-!
# Partial correctness at closed levels

`NeqSteps` is unsatisfiable at every level context `ofNames ks` with a parameter
(`not_neqSteps_imax_ofNames`), and there the conclusion of the `false` direction is false
(`false_run_conv_param`). Partial correctness is therefore stated at closed levels, where
the field `levelFalse` of `NeqSteps` is a theorem (`levelFalse_closed`) and the open steps are the
three remaining fields of `NeqSteps`, collected in `NeqStepsClosed`.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-- **The open steps of partial correctness at closed levels**: `NeqSteps` at `ofNames []`
without the field `levelFalse` of `NeqSteps`, which is a theorem there. -/
structure NeqStepsClosed (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  /-- A `false` run has a refutation derivation (con-leche's side). -/
  algoFalse : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    BridgePair E B (.ofNames []) Γ tys a b x y A →
    ConLeche.isDefEqCore .verified false env d a b = .ok false → AlgNeq env d a b
  /-- Injectivity of neutral terms at types without η (Metalean's side). -/
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}, CtxOK E B (.ofNames []) Γ tys → FvTys tys d w →
    TrX B (.ofNames []) d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames []).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  /-- The other weak-head forms (Metalean's side). -/
  otherConv : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (.ofNames []) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
    ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

theorem NeqStepsClosed.toNeqSteps {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (h : NeqStepsClosed E B env) : NeqSteps E B (.ofNames []) env :=
  neqSteps_closed h.algoFalse h.neInj h.otherConv

/-- **(i) Partial correctness of con-leche's conversion check for all well-typed terms of the
bridge's image at closed levels**, without termination: a `true` run proves the conversion, a
`false` run refutes it. -/
theorem isDefEqCore_partial_correct_closed {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hS : NeqStepsClosed E B env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys a b x y A) :
    (ConLeche.isDefEqCore .verified false env d a b = .ok true → E[Γ] ⊢ x ≡ y : A) ∧
      (ConLeche.isDefEqCore .verified false env d a b = .ok false → ¬ E[Γ] ⊢ x ≡ y : A) :=
  isDefEqCore_partial_correct_all hEC hO hS.toNeqSteps hp

/-- **Witnesses of `NeqStepsClosed`**: each field's hypotheses and conclusion at closed levels
(`algoFalse_witness`, `neInj_witness`, `otherConv_witness`). -/
theorem neqStepsClosed_witnesses :
    (BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) propToPropC
        (.sort .zero) propToPropM (.sort (.succ .zero)) ∧
      ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
        .ok false ∧
      AlgNeq ConLeche.Env.empty 0 (.sort .zero) propToPropC) ∧
    (∃ v : Fin 1, (.var 0 : Expr .nil 0 1) = .var v ∧ (.var 0 : Expr .nil 0 1) = .var v) ∧
    ConLeche.RulesG.DefEq envAx 0 (.const cvAx.name List.nil) (.const cvAx.name List.nil) :=
  ⟨neqSteps_witnesses.1, neqSteps_witnesses.2.2.1, neqSteps_witnesses.2.2.2⟩

/-- **The decision up to declines at closed levels**: where the runs answer or decline
(`ConLecheTermD`), a run on a pair of the image declines, or answers `true` exactly when the
translations are `≡`. -/
theorem isDefEqCore_decides_or_declines_closed {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hS : NeqStepsClosed E B env) (hT : ConLecheTermD E B (.ofNames []) env) {d : Nat}
    {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys a b x y A) :
    (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
      (v = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d a b) :=
  isDefEqCore_decides_or_declines hEC hO hS.toNeqSteps hT hp

end NaturalModel.Norm
