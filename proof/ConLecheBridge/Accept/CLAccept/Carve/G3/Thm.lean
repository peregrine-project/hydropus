import CLAccept.Carve.Accept
import CLAccept.Carve.Ind.ExtendEntry
import CLAccept.Carve.Ind.Heads
import CLAccept.Carve.MathlibBase

/-!
# Theorems in the chain (the con-leche side)

con-leche checks a theorem as a definition whose type is a proposition and stores it by its
statement only (con-leche's `DeclThmRun`: `ConstantValRun`, the proposition check, `ValueFrontRun`; stored as
`thmInfo`, never unfolded). Metalean's loader reads a theorem as an opaque constant
(the entry `.opaque t`, with `t : Prop`). The step:

* `thmRun_derivs`: the run record gives con-leche derivations (`Infer`, `Red`, `DefEq`) by the
  run-to-relation bridge, as `defnRun_derivs` for definitions;
* `accept_thm_step`: with the environment correspondence, the translated type is a proposition
  and the translated value has it (`infer_ml`, `check_closed`, the level reading `TrL.eq_of_isEquiv`);
* `envCorr_thm`: the correspondence extends along the Metalean entry `.opaque t`, the name bound to
  the new opaque head (`extendBindsK`), by the generic step `envCorr_extendL` (a theorem
  is not a definition, so no δ obligation arises).

MetaRocq: `check_wf_env`'s `ConstantDecl` case with an opaque body (`cst_body = None` after the
check), as Lean 4's `add_theorem`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

/-- The binding after a constant named `c` of kind `k` with `nl` level parameters. -/
def extendBindsK (B : CBinds ζ) (c : CName) (k : ConstKind) (nl : Nat) :
    CBinds (ζ.snoc (.const k nl)) where
  const c' := if c' = c then some ⟨nl, fun ls => .const .here ls, fun _ _ => rfl⟩
    else (B.map (.step .refl)).const c'
  lit := (B.map (.step .refl)).lit
  proj := (B.map (.step .refl)).proj

theorem instL_paramLs {ℓ n : Nat} (e : Expr ζ ℓ n) : e{paramLs ℓ} = e := by
  have : paramLs ℓ = (Metalean.Level.param : Metalean.Param ℓ → Metalean.Level ℓ) :=
    funext fun _ => rfl
  rw [this]; exact Expr.instL_param e

/-! ## From the run to derivations -/

theorem thmRun_derivs {env env₂ : ConLeche.Env} {cv : ConLeche.ConstantVal} {value : CExpr}
    (h : ConLeche.Semantics.DeclThmRun env cv value env₂) :
    env.find? cv.name = none ∧
    (∃ stype u, Infer env .full 0 cv.type stype ∧ Red env 0 stype (.sort u) ∧
      ConLeche.Level.isEquiv u .zero = some true) ∧
    (∃ vtype, Infer env .full 0 value vtype ∧ DefEq env 0 vtype cv.type) ∧
    env₂ = ⟨.thmInfo cv :: env.consts, env.tables⟩ := by
  obtain ⟨-, type', value', hcv, ⟨stype, u, hinf, hsort, hu⟩, hvf, henv₂⟩ := h
  obtain ⟨hnone, -, -, -, htype', -, -, -, -⟩ := hcv
  obtain ⟨-, -, hval, -, -, ⟨vtype, hvinf, hdq⟩⟩ := hvf
  subst htype' hval
  refine ⟨Option.isNone_iff_eq_none.mp hnone,
    ⟨stype, u, inferTypeCore_bridge hinf, whnf_bridge (ConLeche.ensureSort_inv hsort), hu⟩,
    ⟨vtype, inferTypeCore_bridge hvinf, isDefEqCore_bridge hdq⟩, ?_⟩
  rw [henv₂]

/-- **One accepted theorem**: its translated type is a proposition and its translated value has
it. -/
theorem accept_thm_step {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    {cv : ConLeche.ConstantVal} {value : CExpr}
    {L₀ : LvCtx} (hEC : EnvCorr E B L₀ env) (hO : Open E B L₀ env)
    (hrun : ConLeche.Semantics.DeclThmRun env cv value env₂)
    {t e : Expr ζ L₀.ℓ 0} (htr : TrX B L₀ 0 0 cv.type t) (hetr : TrX B L₀ 0 0 value e)
    (htw : WPT E B L₀ .nil cv.type t) (hew : WPT E B L₀ .nil value e) :
    E[.nil] ⊢ t : .sort .zero ∧ E[.nil] ⊢ e : t ∧
      env₂ = ⟨.thmInfo cv :: env.consts, env.tables⟩ ∧ env.find? cv.name = none := by
  obtain ⟨hnone, ⟨stype, u, hinfT, hred, hu⟩, ⟨vtype, hinfV, hdq⟩, henv₂⟩ := thmRun_derivs hrun
  obtain ⟨st', hst', hstfv, htst⟩ :=
    infer_ml hEC hO hinfT .nil _ ctxOK_nil (htr.fvTys_zero _ 0) t htr (fun h => nomatch h)
      (fun _ => htw)
  obtain ⟨l, hl, htl⟩ := typed_sort_of_red ctxOK_nil (red_ml hEC hO hred) hstfv hst' htst
  have h0 : l = .zero := TrL.eq_of_isEquiv hl rfl hu
  subst h0
  exact ⟨htl, check_closed hEC hO hinfV hdq hetr hew htr ⟨_, htl⟩, henv₂, hnone⟩

/-! ## The environment step -/

/-- **The environment step for a theorem**: the Metalean entry `.opaque t`, the name bound to the
new head. -/
theorem envCorr_thm {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {cv : ConLeche.ConstantVal}
    (hfresh : env.find? cv.name = none)
    {L₀ : LvCtx} (hL₀ : L₀.Reads cv.levelParams) {t t' e : Expr ζ L₀.ℓ 0}
    (htr : TrX B L₀ 0 0 cv.type t') (ht : E[.nil] ⊢ t ≡ t' : .sort .zero) (he : E[.nil] ⊢ e : t)
    (lps : LvCtx) :
    EnvCorr (E.snoc (.«opaque» t)) (extendBindsK B cv.name .«opaque» L₀.ℓ) lps
      ⟨.thmInfo cv :: env.consts, env.tables⟩ := by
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
  have hnm : (ConLeche.ConstantInfo.thmInfo cv).name = cv.name := rfl
  refine envCorr_extendL hEC (ent := .«opaque» t) (B' := B')
    (env₂ := ⟨.thmInfo cv :: env.consts, env.tables⟩) (.«opaque» he ⟨_, ht.left⟩) ?_ ?_ ?_
    (fun _ => rfl) (fun h => h)
    ?_ lps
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
      have htt : (E.snoc (.«opaque» t))[.nil] ⊢ t.map σ ≡ t'.map σ : (Expr.sort .zero).map σ :=
        Defeq.map (.step .refl) ht
      simp only [Expr.map] at htt
      have htm := htt.left
      have := Defeq.constDF (E := E.snoc (.«opaque» t)) (Γ := .nil) (η := .here)
        (ls := paramLs L₀.ℓ) (l := .zero) (htm.instLevel (paramLs L₀.ℓ))
      have e1 : ((E.snoc (.«opaque» t)).get .here).constType{paramLs L₀.ℓ}.wkClosed (n := 0) =
          t.map σ := instL_paramLs (t.map σ)
      rw [e1] at this
      exact .defeqDF htt this
    · exact absurd (by rw [find?_cons, hnm, ite_eq_right hcn]) hne

end CLAccept
