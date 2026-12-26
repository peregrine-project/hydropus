import NaturalModel.Norm.Norm4Param
import NaturalModel.Norm.Norm4UnitAx

/-!
# Two con-leche axioms bound to one Metalean axiom

`CLAccept.EnvCorr` does not ask the bindings to be injective on names. Over con-leche's
environment `[c₁ : Type, c₂ : Type]` (`envDup`), the bindings `bindsDup` translate both axioms to
the one axiom of Metalean's `[c : Type]` (`axEnv`), and `EnvCorr` holds (`envCorr_dup`). Con-leche
answers `false` on `c₁` and `c₂` (`isDefEqCore_dup`), while their translations are one term, so
the `false` direction fails (`false_run_conv_dup`), and with it the constant-head step
`NeqStepsP.constInj` (`not_neqStepsP_dup`), at every level context.
With `not_neqSteps_UA` (an axiom translated to a unit structure), this shows that the `false`
direction needs bindings that are faithful to con-leche's environment (injective on constant
names, with structures translated to structures), which `EnvCorr` does not state.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- The names `c₁`, `c₂`. -/
def nameD1 : ConLeche.Name := .str .anonymous "c1"
def nameD2 : ConLeche.Name := .str .anonymous "c2"

def cvD1 : ConLeche.ConstantVal := ⟨nameD1, [], .sort (.succ .zero)⟩
def cvD2 : ConLeche.ConstantVal := ⟨nameD2, [], .sort (.succ .zero)⟩

/-- Con-leche's environment `[c₁ : Type, c₂ : Type]`. -/
def envDup : ConLeche.Env := ⟨[.axiomInfo cvD2, .axiomInfo cvD1], []⟩

theorem nameD1_ne : nameD1 ≠ nameD2 := by decide

theorem find_envDup (n : ConLeche.Name) :
    envDup.find? n = if nameD2 = n then some (.axiomInfo cvD2)
      else if nameD1 = n then some (.axiomInfo cvD1) else none := by
  by_cases h2 : nameD2 = n
  · subst h2
    rfl
  · by_cases h1 : nameD1 = n
    · subst h1
      have h' : (nameD2 == nameD1) = false := beq_eq_false_iff_ne.mpr (Ne.symm nameD1_ne)
      simp [envDup, ConLeche.Env.find?, ConLeche.ConstantInfo.name,
        ConLeche.ConstantInfo.toConstantVal, cvD2, cvD1, h']
      exact fun h => h.symm
    · have h2' : (nameD2 == n) = false := beq_eq_false_iff_ne.mpr h2
      have h1' : (nameD1 == n) = false := beq_eq_false_iff_ne.mpr h1
      simp [envDup, ConLeche.Env.find?, ConLeche.ConstantInfo.name,
        ConLeche.ConstantInfo.toConstantVal, cvD2, cvD1, h2, h1, h2', h1']

/-- Both names bound to the head of Metalean's axiom `c`. -/
def bindsDup : CBinds ((Sigs.nil).snoc (.const .axiom 0)) where
  const n := if n = nameD1 ∨ n = nameD2 then bindsAx.const cvAx.name else none
  lit _ := none

theorem bindsDup_const {n : ConLeche.Name} {h : CHead ((Sigs.nil).snoc (.const .axiom 0))}
    (hB : bindsDup.const n = some h) :
    (n = nameD1 ∨ n = nameD2) ∧ bindsAx.const cvAx.name = some h := by
  by_cases hn : n = nameD1 ∨ n = nameD2
  · simp only [bindsDup, hn, ite_true] at hB
    exact ⟨hn, hB⟩
  · simp [bindsDup, hn] at hB

theorem find_envDup_of {n : ConLeche.Name} (hn : n = nameD1 ∨ n = nameD2) :
    ∃ cv, envDup.find? n = some (.axiomInfo cv) ∧ cv.levelParams = [] ∧
      cv.type = .sort (.succ .zero) := by
  rcases hn with rfl | rfl
  · exact ⟨cvD1, by rw [find_envDup]; simp [nameD1_ne.symm], rfl, rfl⟩
  · exact ⟨cvD2, by rw [find_envDup]; simp, rfl, rfl⟩

theorem envCorr_dup (lps : LvCtx) : EnvCorr axEnv bindsDup lps envDup where
  wf := (envCorr_ax lps).wf
  dom hB := by
    obtain ⟨cv, hf, -⟩ := find_envDup_of (bindsDup_const hB).1
    exact ⟨_, hf⟩
  const {c us ci h ls} hf hB hls hlen := by
    obtain ⟨hn, hB'⟩ := bindsDup_const hB
    obtain ⟨cv, hf', hlp, hty⟩ := find_envDup_of hn
    rw [hf'] at hf
    cases hf
    have hlen' : us.length = (ConLeche.ConstantInfo.axiomInfo cvAx).toConstantVal.levelParams.length := by
      simpa [ConLeche.ConstantInfo.toConstantVal, hlp, cvAx] using hlen
    obtain ⟨T, hT, hty'⟩ := (envCorr_ax lps).const (ci := .axiomInfo cvAx) rfl hB' hls hlen'
    refine ⟨T, ?_, hty'⟩
    have e1 : (ConLeche.ConstantInfo.axiomInfo cvAx).toConstantVal.type.instantiateLevelParams
        (ConLeche.ConstantInfo.axiomInfo cvAx).toConstantVal.levelParams us =
        (ConLeche.ConstantInfo.axiomInfo cv).toConstantVal.type.instantiateLevelParams
        (ConLeche.ConstantInfo.axiomInfo cv).toConstantVal.levelParams us := by
      simp [ConLeche.ConstantInfo.toConstantVal, hlp, hty, cvAx]
    rw [e1] at hT
    simp only [ConLeche.ConstantInfo.toConstantVal, hlp, hty] at hT ⊢
    cases hT with
    | sort hn hl => exact .sort hn hl
  delta {c us cv value hints h ls} hf hB hls hlen := by
    obtain ⟨cv', hf', -⟩ := find_envDup_of (bindsDup_const hB).1
    rw [hf'] at hf
    cases hf
  lit hB := by cases hB

theorem whnf_constDup (d : Nat) {n : ConLeche.Name} (hn : n = nameD1 ∨ n = nameD2) :
    ConLeche.whnf .verified false envDup d (.const n List.nil) = .ok (.const n List.nil) := by
  obtain ⟨k, hk⟩ := ConLeche.whnfLoopFuel_succ
  rw [ConLeche.whnf_unfold]
  show ConLeche.whnfLoop (ConLeche.pureFns .verified false envDup) envDup d ConLeche.whnfLoopFuel _ = _
  rw [hk]
  show ConLeche.whnfStep (ConLeche.pureFns .verified false envDup) envDup d _
    (.const n List.nil) = _
  unfold ConLeche.whnfStep
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rcases hn with rfl | rfl <;> rfl

theorem whnf_constDup' (d : Nat) {n : ConLeche.Name} (hn : n = nameD1 ∨ n = nameD2) :
    (ConLeche.pureFns .verified false envDup).whnf d (.const n List.nil) =
      .ok (.const n List.nil) := by
  rw [ConLeche.whnf_def]
  exact whnf_constDup d hn

theorem inferIO_constDup (d : Nat) {n : ConLeche.Name} (hn : n = nameD1 ∨ n = nameD2) :
    (ConLeche.pureFns .verified false envDup).inferIO d (.const n List.nil) =
      .ok (.sort (.succ .zero)) := by
  rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
  rcases hn with rfl | rfl <;> rfl

theorem whnfCore_constDup (c : Bool) (d : Nat) {n : ConLeche.Name} (hn : n = nameD1 ∨ n = nameD2) :
    (ConLeche.pureFns .verified false envDup).whnfCore c d (.const n List.nil) =
      .ok (.const n List.nil) := by
  rw [ConLeche.whnfCore_def, ConLeche.whnfCore_unfold]
  rcases hn with rfl | rfl <;> rfl

theorem find_D1 : envDup.find? nameD1 = some (.axiomInfo cvD1) := rfl
theorem find_D2 : envDup.find? nameD2 = some (.axiomInfo cvD2) := rfl
theorem ctorTarget_D1 : ConLeche.ctorTarget envDup (.const nameD1 List.nil) = none := rfl
theorem ctorTarget_D2 : ConLeche.ctorTarget envDup (.const nameD2 List.nil) = none := rfl

/-- **The run on `c₁` and `c₂` answers `false`**. -/
theorem isDefEqCore_dup (d : Nat) :
    ConLeche.isDefEqCore .verified false envDup d (.const nameD1 List.nil)
      (.const nameD2 List.nil) = .ok false := by
  have hb : (ConLeche.Expr.const nameD1 List.nil == ConLeche.Expr.const nameD2 List.nil) = false :=
    beq_eq_false_iff_ne.mpr fun h => nameD1_ne (ConLeche.Expr.const.inj h).1
  have hz2 : nameD2 ≠ ConLeche.natZeroName := by decide
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, hb, hz2, ConLeche.ctorTargetFor, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, hk,
    ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp, ConLeche.typeSortPW,
    ConLeche.typeSortPWGo,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, whnf_sort_id,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind,
    ConLeche.Level.substPW, inferIO_sort, ConLeche.PropWhen.bindZ,
    whnfCore_constDup _ _ (.inl rfl), whnfCore_constDup _ _ (.inr rfl),
    find_D1, find_D2, ctorTarget_D1, ctorTarget_D2, cvD1, cvD2,
    ConLeche.ConstantInfo.toConstantVal,
    inferIO_constDup _ (.inl rfl), inferIO_constDup _ (.inr rfl), nameD1_ne]
  rfl

/-- The head of Metalean's axiom `c`, which `bindsAx` binds. -/
def headAx : CHead ((Sigs.nil).snoc (.const .axiom 0)) :=
  ⟨0, fun ls => .const .here ls, fun _ _ => rfl⟩

theorem bindsAx_head : bindsAx.const cvAx.name = some headAx := by
  simp [bindsAx, extendBindsK, headAx]

theorem bindsDup_D (n : ConLeche.Name) (hn : n = nameD1 ∨ n = nameD2) :
    bindsDup.const n = some headAx := by
  simp only [bindsDup, hn, ite_true]
  exact bindsAx_head

/-- **The `false` direction fails when two names share a head**, at every level context:
`EnvCorr` holds, `c₁` and `c₂` are a pair of the bridge's image with one translation, and
con-leche answers `false` on them. -/
theorem false_run_conv_dup (lps : LvCtx) :
    EnvCorr axEnv bindsDup lps envDup ∧
      BridgePair axEnv bindsDup lps (.nil : Ctx _ lps.ℓ 0 0) (fun _ => .bvar 0)
        (.const nameD1 List.nil) (.const nameD2 List.nil) (headAx.term (fun i => i.elim0))
        (headAx.term (fun i => i.elim0)) (.sort (.succ .zero)) ∧
      ConLeche.isDefEqCore .verified false envDup 0 (.const nameD1 List.nil)
        (.const nameD2 List.nil) = .ok false ∧
      axEnv[(.nil : Ctx _ lps.ℓ 0 0)] ⊢ headAx.term (fun i => i.elim0) ≡
        headAx.term (fun i => i.elim0) : .sort (.succ .zero) := by
  have hls : TrLs lps List.nil headAx.nl = some (fun i => i.elim0) := by
    simp [TrLs, headAx]
    exact fin0_eq' _ _
  have h1 : TrX bindsDup lps 0 0 (.const nameD1 List.nil) (headAx.term (fun i => i.elim0)) :=
    .const le_rfl (bindsDup_D _ (.inl rfl)) hls
  have h2 : TrX bindsDup lps 0 0 (.const nameD2 List.nil) (headAx.term (fun i => i.elim0)) :=
    .const le_rfl (bindsDup_D _ (.inr rfl)) hls
  obtain ⟨T, hTr, hT⟩ := (envCorr_ax lps).const (ci := .axiomInfo cvAx) rfl bindsAx_head hls rfl
  simp only [ConLeche.ConstantInfo.toConstantVal, cvAx] at hTr
  cases hTr with
  | sort _ hl =>
    cases hl
    exact ⟨envCorr_dup lps, ⟨ctxOK_nil, h1.fvTys_zero _ 0, h2.fvTys_zero _ 0, h1, h2, hT, hT⟩,
      isDefEqCore_dup 0, hT⟩

/-- **`NeqSteps` and `Open` do not hold together** over `[c₁, c₂]` bound to one axiom,
at any level context (`isDefEqCore_false_sound_all` would refute the conversion of one term with
itself). -/
theorem not_open_neqSteps_dup (lps : LvCtx) :
    ¬ (Open axEnv bindsDup lps envDup ∧ NeqSteps axEnv bindsDup lps envDup) := by
  rintro ⟨hO, hS⟩
  obtain ⟨hEC, hp, hrun, hxx⟩ := false_run_conv_dup lps
  exact isDefEqCore_false_sound_all hEC hO hS hp hrun _ hxx

/-- **`NeqStepsP.constInj` fails** over `[c₁, c₂]` bound to one axiom, at every level context
`ofNames ks`. -/
theorem not_neqStepsP_dup (ks : List ConLeche.Name) : ¬ NeqStepsP axEnv bindsDup ks envDup := by
  intro hS
  obtain ⟨hEC, hp, -, hxx⟩ := false_run_conv_dup (.ofNames ks)
  have hI : ConLeche.RulesG.Infer envDup .io 0 (.const nameD1 List.nil) (.sort (.succ .zero)) :=
    .const (ci := .axiomInfo cvD1) find_D1 rfl
  have hnp : ¬ axEnv[(.nil : Ctx _ (LvCtx.ofNames ks).ℓ 0 0)] ⊢
      (.sort (.succ .zero) : Expr _ (LvCtx.ofNames ks).ℓ 0) : .prop := fun h => by
    have h1 := conv_sort_inj hEC.wf .nil (Defeq.sort_inv h)
    exact Level.succ_ne_zero _ h1.symm
  exact hS.constInj hp.ctx hp.tra hp.trb nameD1_ne rfl rfl hI not_unitLike_sort hxx hnp

end NaturalModel.Norm
