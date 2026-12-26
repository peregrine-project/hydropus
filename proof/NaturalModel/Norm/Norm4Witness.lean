import NaturalModel.Norm.Norm4Partial
import NaturalModel.Norm.Norm3ConLecheComplete

/-!
# A refuted pair (witness of `NeqSteps.algoFalse`)

`Prop` and `Prop → Prop`, both of type `Type`, over the empty environments: con-leche's
conversion check answers `false`, and the pair has a refutation derivation (`AlgNeq.sortPi`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

theorem whnfCore_sort_id (env : ConLeche.Env) (d : Nat) (u : ConLeche.Level) (c : Bool) :
    (ConLeche.pureFns .verified false env).whnfCore c d (.sort u) = .ok (.sort u) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

theorem whnfCore_forallE_id (env : ConLeche.Env) (d : Nat) (t b : CExpr) (c : Bool) :
    (ConLeche.pureFns .verified false env).whnfCore c d (.forallE t b) = .ok (.forallE t b) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

theorem inferIO_sort (env : ConLeche.Env) (d : Nat) (u : ConLeche.Level) :
    (ConLeche.pureFns .verified false env).inferIO d (.sort u) = .ok (.sort (.succ u)) := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  rfl

theorem whnf_sort_id (env : ConLeche.Env) (d : Nat) (u : ConLeche.Level) :
    (ConLeche.pureFns .verified false env).whnf d (.sort u) = .ok (.sort u) := by
  rw [ConLeche.whnf_def, ConLeche.whnf_sort]

theorem inferIO_propToProp :
    (ConLeche.pureFns .verified false ConLeche.Env.empty).inferIO 0 propToPropC =
      .ok (.sort (.imax (.succ .zero) (.succ .zero))) := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  simp [ConLeche.inferBodyIO, ConLeche.CoreFns.ioView, inferIO_sort, whnf_sort_id, except_ok_bind,
    ConLeche.ensureSort]
  rfl

theorem unitLikeFuel_succ : ∃ k, ConLeche.unitLikeFuel = k + 1 :=
  ⟨ConLeche.unitLikeFuel - 1, by unfold ConLeche.unitLikeFuel; rfl⟩

theorem isEquiv_two_zero :
    ConLeche.Level.isEquiv (.succ (.succ .zero)) .zero = some false := by
  simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify]
  rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest]

theorem isEquiv_imax_zero :
    ConLeche.Level.isEquiv (.succ (.imax (.succ .zero) (.succ .zero))) .zero = some false := by
  simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify]
  rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest]

theorem defeqLoopFuel_succ : ∃ k, ConLeche.defeqLoopFuel = k + 1 :=
  ⟨ConLeche.defeqLoopFuel - 1, by unfold ConLeche.defeqLoopFuel; rfl⟩

theorem isDefEqCore_prop_propToProp :
    ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
      .ok false := by
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_sort_id,
    whnfCore_forallE_id, hk, ConLeche.lazyDeltaReduction, ConLeche.notProofFast, ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, inferIO_propToProp,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_two_zero, isEquiv_imax_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

/-- `whnf` is the identity on a Π-type. -/
theorem whnf_forallE_id (env : ConLeche.Env) (d : Nat) (t b : CExpr) :
    ConLeche.whnf .verified false env d (.forallE t b) = .ok (.forallE t b) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false env) env d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false env) env d _ (.forallE t b) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rfl

/-- `Prop → Prop` has type `Type` in Metalean. -/
theorem propToPropM_typed_one {n : Nat} {Γ : Ctx .nil 0 0 n} :
    (Env.nil : Env .nil)[Γ] ⊢ propToPropM : .sort (.succ .zero) := by
  have e : (Level.imax (.succ .zero) (.succ .zero) : Level 0) = .succ .zero :=
    Level.ext fun ν => by simp
  have h := propToPropM_typed (Γ := Γ)
  rw [e] at h
  exact h

/-- **Witness of `NeqSteps.algoFalse`**: `Prop` and `Prop → Prop`, both of type `Type`, over the
empty environments, are a pair of the bridge's image; con-leche's conversion check answers `false`
on them; and they have a refutation derivation (`AlgNeq.sortPi`). -/
theorem algoFalse_witness :
    BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) propToPropC
        (.sort .zero) propToPropM (.sort (.succ .zero)) ∧
      ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
        .ok false ∧
      AlgNeq ConLeche.Env.empty 0 (.sort .zero) propToPropC := by
  have htr : TrX (CBinds.empty .nil) (.ofNames []) 0 0 propToPropC propToPropM :=
    .forallE (.sort le_rfl rfl) (.sort (by omega) rfl)
  refine ⟨⟨ctxOK_nil, bridgePair_prop.fva, htr.fvTys_zero _ 0, .sort le_rfl rfl, htr,
    Defeq.sortDF, propToPropM_typed_one⟩, isDefEqCore_prop_propToProp, ?_⟩
  exact .sortPi (ConLeche.whnf_sort _ _ _) (whnf_forallE_id _ _ _ _)

/-- **`NeqSteps` is satisfiable field by field**: the witnesses of its four fields. -/
theorem neqSteps_witnesses :
    (BridgePair (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames [])
        (.nil : Ctx .nil (LvCtx.ofNames []).ℓ 0 0) (fun _ => .bvar 0) (.sort .zero) propToPropC
        (.sort .zero) propToPropM (.sort (.succ .zero)) ∧
      ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
        .ok false ∧
      AlgNeq ConLeche.Env.empty 0 (.sort .zero) propToPropC) ∧
    (ConLeche.Level.isEquiv (.succ .zero) .zero = some false ∧
      (.succ .zero : Level 0) ≠ .zero) ∧
    (∃ v : Fin 1, (.var 0 : Expr .nil 0 1) = .var v ∧ (.var 0 : Expr .nil 0 1) = .var v) ∧
    ConLeche.RulesG.DefEq envAx 0 (.const cvAx.name List.nil) (.const cvAx.name List.nil) :=
  ⟨algoFalse_witness, ⟨levelFalse_witness.2.2.1, levelFalse_witness.2.2.2⟩,
    neInj_witness.2.2.2.2.2.2.2.2, otherConv_witness.2.2.choose_spec.2.2.2.2.2.2.2⟩

end NaturalModel.Norm
