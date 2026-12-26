import CLAccept.Carve.G3.OpaqueC
import CLAccept.Carve.MathlibBase

/-!
# Axioms: the con-leche side

The step for an accepted axiom: its run record gives con-leche derivations (`axiomRun_derivs`),
these give the typing of the translated type (`accept_axiom_step`), and the environment
correspondence extends to the new axiom (`envCorr_axiom`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

theorem axiomRun_derivs {env env₂ : ConLeche.Env} {cv : ConLeche.ConstantVal}
    (h : ConLeche.Semantics.DeclAxiomRun env cv env₂) (hq : cv.name ≠ ConLeche.quotSoundName)
    (hs : cv.name ≠ ConLeche.sorryAxName) :
    env.find? cv.name = none ∧
    (∃ stype u, Infer env .full 0 cv.type stype ∧ Red env 0 stype (.sort u)) ∧
    env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩ := by
  rcases h with ⟨hq', -⟩ | ⟨-, type', -, hcv, hbr⟩
  · exact absurd hq' hq
  obtain ⟨hnone, -, -, -, htype', -, -, ⟨stype, u, hinf, hsort⟩, -⟩ := hcv
  subst htype'
  refine ⟨Option.isNone_iff_eq_none.mp hnone,
    ⟨stype, u, inferTypeCore_bridge hinf, whnf_bridge (ConLeche.ensureSort_inv hsort)⟩, ?_⟩
  rcases hbr with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, -, -, -, -, hn, -⟩
  · rw [h₂]
  · rw [h₂]
  · rw [h₂]
  · exact absurd hn hs

/-- **One accepted axiom**: its translated type is a type. -/
theorem accept_axiom_step {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal}
    {L₀ : LvCtx} (hEC : EnvCorr E B L₀ env) (hO : Open E B L₀ env)
    (hrun : ConLeche.Semantics.DeclAxiomRun env cv env₂) (hq : cv.name ≠ ConLeche.quotSoundName)
    (hs : cv.name ≠ ConLeche.sorryAxName)
    {t : Expr ζ L₀.ℓ 0} (htr : TrX B L₀ 0 0 cv.type t) (htw : WPT E B L₀ .nil cv.type t) :
    E[.nil] ⊢ t typ ∧ env₂ = ⟨.axiomInfo cv :: env.consts, env.tables⟩ ∧
      env.find? cv.name = none := by
  obtain ⟨hnone, ⟨stype, u, hinfT, hred⟩, henv₂⟩ := axiomRun_derivs hrun hq hs
  obtain ⟨st', hst', hstfv, htst⟩ :=
    infer_ml hEC hO hinfT .nil _ ctxOK_nil (htr.fvTys_zero _ 0) t htr (fun h => nomatch h)
      (fun _ => htw)
  obtain ⟨l, -, htl⟩ := typed_sort_of_red ctxOK_nil (red_ml hEC hO hred) hstfv hst' htst
  exact ⟨⟨l, htl⟩, henv₂, hnone⟩

/-- **The environment step for an axiom**: the Metalean entry `.axiom t`. -/
theorem envCorr_axiom {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {cv : ConLeche.ConstantVal}
    (hfresh : env.find? cv.name = none)
    {L₀ : LvCtx} (hL₀ : L₀.Reads cv.levelParams) {t t' : Expr ζ L₀.ℓ 0} {u : Metalean.Level L₀.ℓ}
    (htr : TrX B L₀ 0 0 cv.type t') (ht : E[.nil] ⊢ t ≡ t' : .sort u)
    (lps : LvCtx) :
    EnvCorr (E.snoc (.«axiom» t)) (extendBindsK B cv.name .«axiom» L₀.ℓ) lps
      ⟨.axiomInfo cv :: env.consts, env.tables⟩ := by
  have hnone : B.const cv.name = none := by
    cases hb : B.const cv.name with
    | none => rfl
    | some h =>
      obtain ⟨ci, hci⟩ := (hEC lps).dom hb
      rw [hfresh] at hci; cases hci
  let σ : ζ ⟶ ζ.snoc (.const .«axiom» L₀.ℓ) := .step .refl
  let B' := extendBindsK B cv.name .«axiom» L₀.ℓ
  have hc : ∀ {c h}, (B.map σ).const c = some h → B'.const c = some h := by
    intro c h hcm
    by_cases hcn : c = cv.name
    · subst hcn; simp [CBinds.map, hnone] at hcm
    · simp only [B', extendBindsK, hcn, ite_false]; exact hcm
  have hl : ∀ {l h}, (B.map σ).lit l = some h → B'.lit l = some h := fun h => h
  have hnm : (ConLeche.ConstantInfo.axiomInfo cv).name = cv.name := rfl
  refine envCorr_extendL hEC (ent := .«axiom» t) (B' := B')
    (env₂ := ⟨.axiomInfo cv :: env.consts, env.tables⟩) (.«axiom» ⟨_, ht.left⟩) ?_ ?_ ?_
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
      have htt : (E.snoc (.«axiom» t))[.nil] ⊢ t.map σ ≡ t'.map σ : (Expr.sort u).map σ :=
        Defeq.map (.step .refl) ht
      simp only [Expr.map] at htt
      have htm := htt.left
      have := Defeq.constDF (E := E.snoc (.«axiom» t)) (Γ := .nil) (η := .here)
        (ls := paramLs L₀.ℓ) (l := u{paramLs L₀.ℓ}) (htm.instLevel (paramLs L₀.ℓ))
      have e1 : ((E.snoc (.«axiom» t)).get .here).constType{paramLs L₀.ℓ}.wkClosed (n := 0) =
          t.map σ := instL_paramLs (t.map σ)
      rw [e1] at this
      exact .defeqDF htt this
    · exact absurd (by rw [find?_cons, hnm, ite_eq_right hcn]) hne

end CLAccept
