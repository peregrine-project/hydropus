import NaturalModel.Norm.Norm4Closed
import NaturalModel.Norm.Norm2Refute

/-!
# `neInj` and an axiom translated to a unit structure

`CLAccept.EnvCorr` asks of a constant only that the translation of its con-leche type types its
Metalean head. It allows the con-leche axiom `c : Type` (`envAx`) to be translated to Metalean's
`Unit` (`unitEnv`, a one-constructor structure in `Type`, `bindsUA`; `envCorr_UA`). Metalean
relates any two inhabitants of `Unit` by structure η (`Defeq.etaStruct` with no fields), while for
con-leche `c` is an axiom, which is not unit-like (`not_unitLike_constAx`). So two different
variables `x y : c` have convertible translations (`var_eq_var_UA`), and `NeqSteps.neInj` fails
over this pair of environments at every level context (`not_neqSteps_UA`), as does the closed form
(`not_neqStepsClosed_UA`). The partial-correctness theorems remain true there (vacuously). A
`false` direction over such environments needs a hypothesis that aligns con-leche's
unit-likeness with Metalean's structures, which `EnvCorr` does not state.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The head `Unit` (no universe levels), the translation of `c` in `bindsUA`. -/
def unitHeadUA : CHead ζU where
  nl := 0
  term _ := .ind ηU 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  term_inst ls σ := by
    show Expr.ind _ _ _ _ _ = _
    congr 1 <;> exact fin0_eq' _ _

/-- `Unit : Type` at every level context. -/
theorem ty_unitL {ℓ n : Nat} {Γ : Ctx ζU ℓ 0 n} :
    unitEnv[Γ] ⊢ (.ind ηU 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) :
      Expr ζU ℓ n) : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := unitEnv) (Γ := Γ) (η := ηU) (s := 0) (ls := fun i => i.elim0)
    (ps₁ := fun i => i.elim0) (ps₂ := fun i => i.elim0) (is₁ := fun i => i.elim0)
    (is₂ := fun i => i.elim0) (fun p => p.elim0) (fun i => i.elim0)
  rw [unitEnv_block] at h
  exact h

/-- The bindings that translate con-leche's axiom `c` to Metalean's `Unit`. -/
def bindsUA : CBinds ζU where
  const c := if c = cvAx.name then some unitHeadUA else none
  lit _ := none

theorem find_envAx : envAx.find? cvAx.name = some (.axiomInfo cvAx) := rfl

theorem find_envAx_any (n : ConLeche.Name) :
    envAx.find? n = if cvAx.name = n then some (.axiomInfo cvAx) else none := by
  by_cases h : cvAx.name = n
  · subst h
    rfl
  · have h' : (cvAx.name == n) = false := beq_eq_false_iff_ne.mpr h
    simp [envAx, ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.Env.empty,
      ConLeche.ConstantInfo.toConstantVal, h, h']

theorem envCorr_UA (lps : LvCtx) : EnvCorr unitEnv bindsUA lps envAx where
  wf := unitEnv_wf
  dom {c h} hB := by
    by_cases hc : c = cvAx.name
    · subst hc
      exact ⟨_, find_envAx⟩
    · simp [bindsUA, hc] at hB
  const {c us ci h ls} hf hB hls hlen := by
    by_cases hc : c = cvAx.name
    · subst hc
      simp [bindsUA] at hB
      subst hB
      rw [find_envAx] at hf
      cases hf
      exact ⟨.sort (.succ .zero), .sort le_rfl rfl, ty_unitL⟩
    · simp [bindsUA, hc] at hB
  delta {c us cv value hints h ls} hf hB hls hlen := by
    by_cases hc : c = cvAx.name
    · subst hc
      rw [find_envAx] at hf
      cases hf
    · simp [bindsUA, hc] at hB
  lit hB := by cases hB

/-- `Unit` at every level context and depth. -/
abbrev unitL {ℓ n : Nat} : Expr ζU ℓ n :=
  .ind ηU 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

@[simp] theorem unitL_wk {ℓ n : Nat} : (unitL : Expr ζU ℓ n).wk = unitL := by
  simp [unitL, Expr.wk]
  exact fin0_eq' _ _

theorem wkClosed_unitHeadUA {ℓ : Nat} (ls : Fin 0 → Level ℓ) :
    ∀ {n : Nat}, (unitHeadUA.term ls).wkClosed (n := n) = (unitL : Expr ζU ℓ n)
  | 0 => rfl
  | n + 1 => by
    show ((unitHeadUA.term ls).wkClosed (n := n)).wk = _
    rw [wkClosed_unitHeadUA ls (n := n)]
    show Expr.ind _ _ _ _ _ = _
    congr 1 <;> exact fin0_eq' _ _

/-- Every inhabitant of `Unit` is `Unit.unit` (structure η, no fields), at every level context. -/
theorem unit_eta {ℓ n : Nat} {Γ : Ctx ζU ℓ 0 n} {e : Expr ζU ℓ n}
    (he : unitEnv[Γ] ⊢ e : unitL) :
    unitEnv[Γ] ⊢ e ≡ (.ctor ηU 0 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0)) : unitL := by
  have hreb : unit_structure.rebuildTerm ηU (fun i => i.elim0) (fun i => i.elim0) e =
      (.ctor ηU 0 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) : Expr ζU ℓ n) := by
    simp only [Inductive.IsStructure.rebuildTerm]
    congr 1
    exact fin0_eq' _ _
  have hc : unitEnv[Γ] ⊢ unit_structure.rebuildTerm ηU (fun i => i.elim0) (fun i => i.elim0) e :
      unitL := by
    rw [hreb]
    have h := Defeq.ctorDF (E := unitEnv) (Γ := Γ) (η := ηU) (s := 0) (c := 0)
      (ls := fun i => i.elim0) (ps₁ := fun i => i.elim0) (ps₂ := fun i => i.elim0)
      (fds₁ := fun i => i.elim0) (fds₂ := fun i => i.elim0) (recFds₁ := fun i => i.elim0)
      (recFds₂ := fun i => i.elim0) (fieldLevels := fun i => i.elim0)
      (recFieldLevels := fun i => i.elim0)
      (fun p => p.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
      (fun f => f.elim0)
      (by rw [fin0_eq' (((unitEnv.get ηU).block.ctors 0 0).targetIndex _ _ _) (fun i => i.elim0),
            unitEnv_block]; exact ty_unitL)
    rw [fin0_eq' (((unitEnv.get ηU).block.ctors 0 0).targetIndex _ _ _) (fun i => i.elim0)] at h
    exact h
  have h := Defeq.etaStruct (E := unitEnv) (Γ := Γ) unit_structure (fun p => p.elim0) he hc
  rw [hreb] at h
  exact h.symm

/-- The con-leche type `c` of the two variables. -/
abbrev cC : CExpr := .const cvAx.name List.nil

/-- An axiom of `[c : Type]` does not reduce. -/
theorem red_constAx_eq {d : Nat} {e e' : CExpr} (h : ConLeche.RulesG.Red envAx d e e') :
    e = cC → e' = cC := by
  refine ConLeche.RulesG.Red.rec
    (motive_1 := fun _ e e' _ => e = cC → e' = cC)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True) (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ => True) (motive_9 := fun _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ => True) (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True) (motive_13 := fun _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intros
    first
    | trivial
    | (subst_vars; simp_all [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn, find_envAx_any])

/-- The axiom `c` is not unit-like for con-leche. -/
theorem not_unitLike_constAx {d : Nat} : ¬ ConLeche.RulesG.UnitLike envAx d cC := by
  intro h
  cases h with
  | pi hr _ => cases red_constAx_eq hr rfl
  | struct hr hs _ =>
    rw [red_constAx_eq hr rfl] at hs
    simp [ConLeche.unitLikeShape, ConLeche.Expr.getAppFn, find_envAx] at hs

/-- **Two different variables of type `c` have convertible translations** (structure η in
Metalean): `x ≡ y : Unit` in `[x : Unit, y : Unit]`. -/
theorem var_eq_var_UA {ℓ : Nat} :
    unitEnv[(((Ctx.nil : Ctx ζU ℓ 0 0).snoc unitL).snoc unitL)] ⊢ .var 0 ≡ .var 1 : unitL := by
  have h0 := Defeq.var (E := unitEnv) (Γ := ((Ctx.nil : Ctx ζU ℓ 0 0).snoc unitL).snoc unitL)
    (v := 0) (l := .succ .zero) (by simpa [Ctx.get] using ty_unitL)
  have h1 := Defeq.var (E := unitEnv) (Γ := ((Ctx.nil : Ctx ζU ℓ 0 0).snoc unitL).snoc unitL)
    (v := 1) (l := .succ .zero) (by simpa [Ctx.get] using ty_unitL)
  simp [Ctx.get] at h0 h1
  exact (unit_eta h0).trans (unit_eta h1).symm

/-- **`NeqSteps` fails over `[c : Type]` translated to `Unit`**, at every level context, although
`EnvCorr` holds (`envCorr_UA`): `neInj` at `x y : c`. -/
theorem not_neqSteps_UA (lps : LvCtx) : ¬ NeqSteps unitEnv bindsUA lps envAx := by
  intro hS
  have hB : bindsUA.const cvAx.name = some unitHeadUA := by simp [bindsUA]
  have hls : TrLs lps List.nil 0 = some (fun i => i.elim0) := by
    simp [TrLs]
    exact fin0_eq' _ _
  have hT : ∀ k, TrX bindsUA lps k k cC (unitL : Expr ζU lps.ℓ k) := fun k => by
    have h := TrX.const (B := bindsUA) (lps := lps) (d := k) (n := k) le_rfl hB hls
    rwa [wkClosed_unitHeadUA] at h
  have hc := (ctxOK_nil.snoc (hT 0) trivial ⟨_, ty_unitL⟩).snoc (hT 1) trivial ⟨_, ty_unitL⟩
  have hΓ : unitEnv[(((Ctx.nil : Ctx ζU lps.ℓ 0 0).snoc unitL).snoc unitL)] ⊢ ok := hc.wf
  have hnp : ¬ unitEnv[(((Ctx.nil : Ctx ζU lps.ℓ 0 0).snoc unitL).snoc unitL)] ⊢
      (unitL : Expr ζU lps.ℓ 2) : .prop := fun h => by
    have h1 := conv_sort_inj unitEnv_wf hΓ (Defeq.uniqTy unitEnv_wf hΓ h ty_unitL)
    exact Level.succ_ne_zero _ h1.symm
  have := hS.neInj (d := 2) (w := .fvar 0 cC) (tw := cC) hc ⟨by omega, rfl⟩
    (.fvar (by omega) le_rfl) (.fvar (by omega)) not_unitLike_constAx (by simp [VarHead])
    (by simp [VarHead])
    var_eq_var_UA hnp
  rcases this with ⟨v, h1, h2⟩ | ⟨f₁, a₁, f₂, a₂, T, T', h1, -⟩
  · rw [← h1] at h2
    cases h2
  · cases h1

theorem not_neqStepsClosed_UA : ¬ NeqStepsClosed unitEnv bindsUA envAx :=
  fun h => not_neqSteps_UA _ h.toNeqSteps

theorem whnf_constAx' (d : Nat) :
    (ConLeche.pureFns .verified false envAx).whnf d cC = .ok cC := by
  rw [ConLeche.whnf_def]
  exact whnf_constAx d

theorem inferIO_constAx (d : Nat) :
    (ConLeche.pureFns .verified false envAx).inferIO d cC = .ok (.sort (.succ .zero)) := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  simp [ConLeche.inferBodyIO, find_envAx_any]
  rfl

/-- **The run on two different variables of type `c` answers `false`** (con-leche's side). -/
theorem isDefEqCore_fvar_constAx {d i j : Nat} (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    ConLeche.isDefEqCore .verified false envAx d (.fvar i cC) (.fvar j cC) = .ok false := by
  have hb : (ConLeche.Expr.fvar i cC == ConLeche.Expr.fvar j cC) = false :=
    beq_eq_false_iff_ne.mpr fun h => hij (ConLeche.Expr.fvar.inj h).1
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, hb, hij, ConLeche.ctorTargetFor, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_fvar_id, hk,
    ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp, ConLeche.typeSortPW,
    ConLeche.typeSortPWGo,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, whnf_sort_id, inferIO_fvar envAx hi,
    inferIO_fvar envAx hj,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind,
    find_envAx_any, whnf_constAx', inferIO_constAx]
  rfl

/-- The variable types `[x : c, y : c]`. -/
abbrev tysUA : Nat → CExpr := extendTys (extendTys (fun _ => .bvar 0) 0 cC) 1 cC

/-- The context `[x : Unit, y : Unit]`. -/
abbrev ctxUA (ℓ : Nat) : Ctx ζU ℓ 0 2 := ((Ctx.nil : Ctx ζU ℓ 0 0).snoc unitL).snoc unitL

theorem trX_cC (lps : LvCtx) (k : Nat) : TrX bindsUA lps k k cC (unitL : Expr ζU lps.ℓ k) := by
  have hB : bindsUA.const cvAx.name = some unitHeadUA := by simp [bindsUA]
  have hls : TrLs lps List.nil 0 = some (fun i => i.elim0) := by
    simp [TrLs]
    exact fin0_eq' _ _
  have h := TrX.const (B := bindsUA) (lps := lps) (d := k) (n := k) le_rfl hB hls
  rwa [wkClosed_unitHeadUA] at h

theorem ctxOK_UA (lps : LvCtx) : CtxOK unitEnv bindsUA lps (ctxUA lps.ℓ) tysUA :=
  (ctxOK_nil.snoc (trX_cC lps 0) trivial ⟨_, ty_unitL⟩).snoc (trX_cC lps 1) trivial ⟨_, ty_unitL⟩

/-- **The `false` direction fails over `[c : Type]` translated to `Unit`**, at every level
context: `EnvCorr` holds, `x` and `y` are a pair of the bridge's image, con-leche answers `false`,
and their translations are convertible. -/
theorem false_run_conv_UA (lps : LvCtx) :
    EnvCorr unitEnv bindsUA lps envAx ∧
    BridgePair unitEnv bindsUA lps (ctxUA lps.ℓ) tysUA (.fvar 0 cC) (.fvar 1 cC) (.var 0)
      (.var 1) unitL ∧
    ConLeche.isDefEqCore .verified false envAx 2 (.fvar 0 cC) (.fvar 1 cC) = .ok false ∧
    unitEnv[ctxUA lps.ℓ] ⊢ .var 0 ≡ .var 1 : unitL :=
  ⟨envCorr_UA lps, ⟨ctxOK_UA lps, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, .fvar (by omega) le_rfl,
    .fvar (by omega) le_rfl, var_eq_var_UA.left, var_eq_var_UA.right⟩,
    isDefEqCore_fvar_constAx (by omega) (by omega) (by omega), var_eq_var_UA⟩

end NaturalModel.Norm
