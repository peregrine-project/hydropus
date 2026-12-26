import CLAccept.Carve.G3.Thm
import CLAccept.Carve.MathlibBase

/-!
# Opaque constants: the con-leche side

The step for an accepted `opaque` declaration: its run record gives con-leche derivations
(`opaqueRun_derivs`), these give the typing of the translated type and value
(`accept_opaque_step`), and the environment correspondence extends to the new opaque constant
(`envCorr_opaque`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

theorem opaqueRun_derivs {env env₂ : ConLeche.Env} {cv : ConLeche.ConstantVal} {value : CExpr}
    (h : ConLeche.Semantics.DeclOpaqueRun env cv value env₂) :
    env.find? cv.name = none ∧
    (∃ stype u, Infer env .full 0 cv.type stype ∧ Red env 0 stype (.sort u)) ∧
    (∃ vtype, Infer env .full 0 value vtype ∧ DefEq env 0 vtype cv.type) ∧
    env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩ := by
  obtain ⟨-, type', value', hcv, hvf, henv₂, -⟩ := h
  obtain ⟨hnone, -, -, -, htype', -, -, ⟨stype, u, hinf, hsort⟩, -⟩ := hcv
  obtain ⟨-, -, hval, -, -, ⟨vtype, hvinf, hdq⟩⟩ := hvf
  subst htype' hval
  refine ⟨Option.isNone_iff_eq_none.mp hnone,
    ⟨stype, u, inferTypeCore_bridge hinf, whnf_bridge (ConLeche.ensureSort_inv hsort)⟩,
    ⟨vtype, inferTypeCore_bridge hvinf, isDefEqCore_bridge hdq⟩, ?_⟩
  rw [henv₂]

/-- **One accepted opaque constant**: its translated type is a type and its translated value has
it. -/
theorem accept_opaque_step {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal} {value : CExpr}
    {L₀ : LvCtx} (hEC : EnvCorr E B L₀ env) (hO : Open E B L₀ env)
    (hrun : ConLeche.Semantics.DeclOpaqueRun env cv value env₂)
    {t e : Expr ζ L₀.ℓ 0} (htr : TrX B L₀ 0 0 cv.type t) (hetr : TrX B L₀ 0 0 value e)
    (htw : WPT E B L₀ .nil cv.type t) (hew : WPT E B L₀ .nil value e) :
    E[.nil] ⊢ t typ ∧ E[.nil] ⊢ e : t ∧
      env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩ ∧ env.find? cv.name = none := by
  obtain ⟨hnone, ⟨stype, u, hinfT, hred⟩, ⟨vtype, hinfV, hdq⟩, henv₂⟩ := opaqueRun_derivs hrun
  obtain ⟨st', hst', hstfv, htst⟩ :=
    infer_ml hEC hO hinfT .nil _ ctxOK_nil (htr.fvTys_zero _ 0) t htr (fun h => nomatch h)
      (fun _ => htw)
  obtain ⟨l, -, htl⟩ := typed_sort_of_red ctxOK_nil (red_ml hEC hO hred) hstfv hst' htst
  exact ⟨⟨l, htl⟩, check_closed hEC hO hinfV hdq hetr hew htr ⟨l, htl⟩, henv₂, hnone⟩

/-- **The environment step for an opaque constant**: the Metalean entry `.opaque t`; con-leche
stores the constant as an axiom. -/
theorem envCorr_opaque {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {cv : ConLeche.ConstantVal}
    (hfresh : env.find? cv.name = none)
    {L₀ : LvCtx} (hL₀ : L₀.Reads cv.levelParams) {t t' e : Expr ζ L₀.ℓ 0} {u : Metalean.Level L₀.ℓ}
    (htr : TrX B L₀ 0 0 cv.type t') (ht : E[.nil] ⊢ t ≡ t' : .sort u) (he : E[.nil] ⊢ e : t)
    (lps : LvCtx) :
    EnvCorr (E.snoc (.«opaque» t)) (extendBindsK B cv.name .«opaque» L₀.ℓ) lps
      ⟨.axiomInfo cv :: env.consts, env.tables⟩ := by
  have hnone : B.const cv.name = none := by
    cases hb : B.const cv.name with
    | none => rfl
    | some h =>
      obtain ⟨ci, hci⟩ := (hEC lps).dom hb
      rw [hfresh] at hci; cases hci
  let σ : ζ ⟶ ζ.snoc (.const .«opaque» L₀.ℓ) := .step .refl
  let B' := extendBindsK B cv.name .«opaque» L₀.ℓ
  have hc : ∀ {c h}, (B.map σ).const c = some h → B'.const c = some h := by
    intro c h hcm
    by_cases hcn : c = cv.name
    · subst hcn; simp [CBinds.map, hnone] at hcm
    · simp only [B', extendBindsK, hcn, ite_false]; exact hcm
  have hl : ∀ {l h}, (B.map σ).lit l = some h → B'.lit l = some h := fun h => h
  have hnm : (ConLeche.ConstantInfo.axiomInfo cv).name = cv.name := rfl
  refine envCorr_extendL hEC (ent := .«opaque» t) (B' := B')
    (env₂ := ⟨.axiomInfo cv :: env.consts, env.tables⟩) (.«opaque» he ⟨_, ht.left⟩) ?_ ?_ ?_
    (fun _ => rfl) (fun h => h) ?_ lps
  · intro c hne
    by_cases hcn : cv.name = c
    · subst hcn; exact hfresh
    · exact absurd (by rw [find?_cons, hnm, ite_eq_right hcn]) hne
  · intro c ci hf hne
    by_cases hcn : cv.name = c
    · subst hcn
      rw [find?_cons, hnm, ite_eq_left rfl, Option.some.injEq] at hf
      subst hf; trivial
    · exact absurd (by rw [find?_cons, hnm, ite_eq_right hcn]) hne
  · intro c hsame
    by_cases hcn : c = cv.name
    · subst hcn
      rw [find?_cons, hnm, ite_eq_left rfl, hfresh] at hsame; cases hsame
    · show B'.const c = _
      simp only [B', extendBindsK, hcn, ite_false]
  · intro c ci h hf hne hb
    by_cases hcn : cv.name = c
    · subst hcn
      rw [find?_cons, hnm, ite_eq_left rfl, Option.some.injEq] at hf
      subst hf
      simp only [B', extendBindsK, ite_true, Option.some.injEq] at hb
      subst hb
      refine ⟨L₀.idx, hL₀, (t'.map σ), ((htr.map σ).mono hc hl (fun h => h)), ?_⟩
      have htt : (E.snoc (.«opaque» t))[.nil] ⊢ t.map σ ≡ t'.map σ : (Expr.sort u).map σ :=
        Defeq.map (.step .refl) ht
      simp only [Expr.map] at htt
      have htm := htt.left
      have := Defeq.constDF (E := E.snoc (.«opaque» t)) (Γ := .nil) (η := .here)
        (ls := paramLs L₀.ℓ) (l := u{paramLs L₀.ℓ}) (htm.instLevel (paramLs L₀.ℓ))
      have e1 : ((E.snoc (.«opaque» t)).get .here).constType{paramLs L₀.ℓ}.wkClosed (n := 0) =
          t.map σ := instL_paramLs (t.map σ)
      rw [e1] at this
      exact .defeqDF htt this
    · exact absurd (by rw [find?_cons, hnm, ite_eq_right hcn]) hne

end CLAccept
