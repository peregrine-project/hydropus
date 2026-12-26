import NaturalModel.Norm.Norm4WhnfStuck
import NaturalModel.Norm.Norm4Witness

/-!
# Refutation derivations at a level parameter

At a level context with a parameter the `false` direction is false in general: con-leche's level
comparison answers `false` on two levels with `imax` that agree at every assignment
(`false_run_conv_ofNames`), so the field `levelFalse` of `NeqSteps` fails there
(`not_neqSteps_imax_ofNames`); and con-leche's rules do not relate `c.{M}` and `c.{u}` (`M` beyond
the level fuel), so the field `otherConv` of `NeqSteps` fails over universe-polymorphic constants
(`not_neqSteps_param`).

This file restricts the statement to the level comparisons that a refutation derivation makes:
`AlgNeqP` is `AlgNeq` whose level refutations (two sorts, the not-a-proof test against `0`, two
level lists of one constant) are on levels whose simplification has no `imax` (`MaxS`), and with
two cases for constant heads: two constants with different names (`constName`), and one constant
at level lists that con-leche compares `false` (`constLv`). The remaining weak-head forms
(`other`) exclude two constant heads. Its soundness `algNeqP_sound` holds at every level context
`ofNames ks`, with the level steps discharged (`levelFalse_maxS`, and its lift to lists
`trLs_ne_of_isEquivList`) and the open steps `NeqStepsP` on Metalean's side: the fields `neInj` (as
in `NeqSteps`), `constInj` and `constLvInj` (injectivity of constant heads at types that are neither
propositions nor unit-like) and `otherConvP` (the field `otherConv` of `NeqSteps` without two
constant heads, which the counterexample of `not_neqSteps_param` is). Whether a `false` run has such
a derivation is a property of the run (`AlgNeqP` in place of `AlgNeq` in the field `algoFalse` of
`NeqSteps`); the counterexample of
`false_run_conv_ofNames` has none, since its levels have `imax` after simplification.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-- A level whose simplification has no `imax`. -/
def MaxS (u : ConLeche.Level) : Prop := MaxL (ConLeche.Level.simplify u)

theorem maxS_zero : MaxS .zero := by
  simp [MaxS, ConLeche.Level.simplify, MaxL]

/-- A constant (without arguments). -/
def ConstHead : CExpr → Prop
  | .const _ _ => True
  | _ => False

/-- `NotProofC` with the level of the sort restricted to `MaxS`. -/
def NotProofCP (env : ConLeche.Env) (d : Nat) (a : CExpr) : Prop :=
  ∃ (ta tta : CExpr) (u : ConLeche.Level), ConLeche.RulesG.Infer env .io d a ta ∧
    ConLeche.RulesG.Infer env .io d ta tta ∧ ConLeche.RulesG.Red env d tta (.sort u) ∧
    MaxS u ∧ ConLeche.Level.isEquiv u .zero = some false

/-- `NeutralC` with `NotProofCP`. -/
def NeutralCP (env : ConLeche.Env) (d : Nat) (w : CExpr) : Prop :=
  NotProofCP env d w ∧ ∃ tw, ConLeche.RulesG.Infer env .io d w tw ∧
    ¬ ConLeche.RulesG.UnitLike env d tw

/-- **A refutation derivation whose level refutations have no `imax`** (after simplification),
with cases for constant heads. -/
inductive AlgNeqP (env : ConLeche.Env) : Nat → CExpr → CExpr → Prop
  | ty {d : Nat} {a b ta tb : CExpr} :
      ConLeche.RulesG.Infer env .io d a ta → ConLeche.RulesG.Infer env .io d b tb →
      AlgNeqP env d ta tb → AlgNeqP env d a b
  | sort {d : Nat} {a b : CExpr} {u v : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.sort u) →
      ConLeche.whnf .verified false env d b = .ok (.sort v) → MaxS u → MaxS v →
      ConLeche.Level.isEquiv u v = some false → AlgNeqP env d a b
  | sortPi {d : Nat} {a b ty body : CExpr} {u : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.sort u) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty body) → AlgNeqP env d a b
  | piSort {d : Nat} {a b ty body : CExpr} {u : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty body) →
      ConLeche.whnf .verified false env d b = .ok (.sort u) → AlgNeqP env d a b
  | piDom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      AlgNeqP env d ty₁ ty₂ → AlgNeqP env d a b
  | piBody {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      AlgNeqP env (d + 1) (body₁.instantiate1 (.fvar d ty₂)) (body₂.instantiate1 (.fvar d ty₂)) →
      AlgNeqP env d a b
  | lamDom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      AlgNeqP env d ty₁ ty₂ → AlgNeqP env d a b
  | lamBody {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      AlgNeqP env (d + 1) (body₁.instantiate1 (.fvar d ty₂)) (body₂.instantiate1 (.fvar d ty₂)) →
      AlgNeqP env d a b
  | etaL {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok w → ¬ IsLam w →
      AlgNeqP env (d + 1) (body₁.instantiate1 (.fvar d ty₁)) (.app w (.fvar d ty₁)) →
      AlgNeqP env d a b
  | etaR {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d a = .ok w → ¬ IsLam w →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₁ body₁) →
      AlgNeqP env (d + 1) (.app w (.fvar d ty₁)) (body₁.instantiate1 (.fvar d ty₁)) →
      AlgNeqP env d a b
  | neVar {d i j : Nat} {a b ty₁ ty₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.fvar i ty₁) →
      ConLeche.whnf .verified false env d b = .ok (.fvar j ty₂) →
      NeutralCP env d (.fvar i ty₁) → i ≠ j → AlgNeqP env d a b
  | neVarApp {d i : Nat} {a b ty₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.fvar i ty₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₂ →
      NeutralCP env d (.fvar i ty₁) → AlgNeqP env d a b
  | neAppVar {d j : Nat} {a b f₁ a₁ ty₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.fvar j ty₂) → FvarSpine f₁ →
      NeutralCP env d (.app f₁ a₁) → AlgNeqP env d a b
  | neFn {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₁ → FvarSpine f₂ →
      NeutralCP env d (.app f₁ a₁) → AlgNeqP env d f₁ f₂ → AlgNeqP env d a b
  | neArg {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₁ → FvarSpine f₂ →
      NeutralCP env d (.app f₁ a₁) → AlgNeqP env d a₁ a₂ → AlgNeqP env d a b
  | constName {d : Nat} {a b : CExpr} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.const c us) →
      ConLeche.whnf .verified false env d b = .ok (.const c' us') → c ≠ c' →
      NeutralCP env d (.const c us) → AlgNeqP env d a b
  | constLv {d : Nat} {a b : CExpr} {c : ConLeche.Name} {us us' : List ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.const c us) →
      ConLeche.whnf .verified false env d b = .ok (.const c us') → (∀ u ∈ us, MaxS u) →
      (∀ u ∈ us', MaxS u) → ConLeche.Level.isEquivList us us' = some false →
      NeutralCP env d (.const c us) → AlgNeqP env d a b
  | other {d : Nat} {a b wa wb : CExpr} :
      ConLeche.whnf .verified false env d a = .ok wa →
      ConLeche.whnf .verified false env d b = .ok wb → NotProofCP env d wa →
      ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
      ¬ (ConstHead wa ∧ ConstHead wb) → ¬ IsLam wa → ¬ IsLam wb →
      ¬ ConLeche.RulesG.DefEq env d wa wb → AlgNeqP env d a b

/-! ## Level lists -/

theorem mapM_cons_some {α β : Type} {f : α → Option β} {v : α} {vs : List α} {L : List β}
    (h : (v :: vs).mapM f = some L) : ∃ l L₀, f v = some l ∧ vs.mapM f = some L₀ ∧ L = l :: L₀ := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, L₀, hL₀, h⟩ := h
  exact ⟨l, L₀, hl, hL₀, (Option.some.inj h).symm⟩

theorem mapM_ne_of_isEquivList (ks : List ConLeche.Name) :
    ∀ {us us' : List ConLeche.Level} {L L' : List (Level (LvCtx.ofNames ks).ℓ)},
      us.mapM (TrL (.ofNames ks)) = some L → us'.mapM (TrL (.ofNames ks)) = some L' →
      (∀ u ∈ us, MaxS u) → (∀ u ∈ us', MaxS u) →
      ConLeche.Level.isEquivList us us' = some false → L ≠ L' := by
  intro us
  induction us with
  | nil =>
    intro us' L L' h1 h2 _ _ he
    cases us' with
    | nil => simp [ConLeche.Level.isEquivList] at he
    | cons v vs =>
      simp at h1
      subst h1
      obtain ⟨l, L₀, -, -, rfl⟩ := mapM_cons_some h2
      exact fun h => by cases h
  | cons u us ih =>
    intro us' L L' h1 h2 hm hm' he
    obtain ⟨l, L₀, hl, hL₀, rfl⟩ := mapM_cons_some h1
    cases us' with
    | nil =>
      simp at h2
      subst h2
      exact fun h => by cases h
    | cons v vs =>
      obtain ⟨l', L₀', hl', hL₀', rfl⟩ := mapM_cons_some h2
      intro heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      cases hb : ConLeche.Level.isEquiv u v with
      | none => simp [ConLeche.Level.isEquivList, hb] at he
      | some b =>
        cases b with
        | false =>
          exact levelFalse_maxS ks (hm u (by simp)) (hm' v (by simp)) hl hl' hb rfl
        | true =>
          have he' : ConLeche.Level.isEquivList us vs = some false := by
            simpa [ConLeche.Level.isEquivList, hb] using he
          exact ih hL₀ hL₀' (fun x hx => hm x (by simp [hx])) (fun x hx => hm' x (by simp [hx]))
            he' rfl

theorem trLs_ne_of_isEquivList (ks : List ConLeche.Name) {us us' : List ConLeche.Level} {k : Nat}
    {ls ls' : Fin k → Level (LvCtx.ofNames ks).ℓ} (hmu : ∀ u ∈ us, MaxS u)
    (hmv : ∀ u ∈ us', MaxS u) (hls : TrLs (.ofNames ks) us k = some ls)
    (hls' : TrLs (.ofNames ks) us' k = some ls')
    (h : ConLeche.Level.isEquivList us us' = some false) : ls ≠ ls' := by
  intro heq
  subst heq
  simp only [TrLs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls hls'
  obtain ⟨L, hL, hls⟩ := hls
  obtain ⟨L', hL', hls'⟩ := hls'
  split at hls
  · split at hls'
    · rename_i h1 h2
      apply mapM_ne_of_isEquivList ks hL hL' hmu hmv h
      apply List.ext_getElem (h1.trans h2.symm)
      intro i hi hi'
      have e1 := congrFun (Option.some.inj hls) ⟨i, h1 ▸ hi⟩
      have e2 := congrFun (Option.some.inj hls') ⟨i, h1 ▸ hi⟩
      simpa using e1.trans e2.symm
    · cases hls'
  · cases hls

/-! ## The open steps at a level context `ofNames ks` -/

/-- **The open steps of `algNeqP_sound`** (Metalean's side), at the level context `ofNames ks`. -/
structure NeqStepsP (E : Env ζ) (B : CBinds ζ) (ks : List ConLeche.Name) (env : ConLeche.Env) :
    Prop where
  /-- Injectivity of neutral terms at types without η (as `NeqSteps.neInj`). -/
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}, CtxOK E B (LvCtx.ofNames ks) Γ tys → FvTys tys d w → TrX B (LvCtx.ofNames ks) d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames ks).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  /-- **Constants with different names** that con-leche's δ-step does not unfold
  (`whnf_const_stuck`) are not convertible at a type that is neither a proposition nor unit-like
  (for con-leche). -/
  constInj : ∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → TrX B (.ofNames ks) d d (.const c us) x →
    TrX B (.ofNames ks) d d (.const c' us') y → c ≠ c' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.unfoldDefinition env (.const c' us') = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop → False
  /-- **A constant at two different level vectors**, not unfolded by con-leche's δ-step, is not
  convertible to itself at a type that is neither a proposition nor unit-like (for con-leche). -/
  constLvInj : ∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead ζ}
    {ls ls' : Fin h.nl → Level (LvCtx.ofNames ks).ℓ} {tw : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    CtxOK E B (.ofNames ks) Γ tys → B.const c = some h →
    TrLs (.ofNames ks) us h.nl = some ls → TrLs (.ofNames ks) us' h.nl = some ls' → ls ≠ ls' →
    ConLeche.unfoldDefinition env (.const c us) = none →
    ConLeche.RulesG.Infer env .io d (.const c us) tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    E[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ E[Γ] ⊢ A : .prop → False
  /-- **The other weak-head forms, without two constant heads** (as `NeqSteps.otherConv`). -/
  otherConvP : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B (LvCtx.ofNames ks) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
    ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ (ConstHead wa ∧ ConstHead wb) →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-! ## Soundness -/

section Sound

variable {E : Env ζ} {B : CBinds ζ} {ks : List ConLeche.Name} {env : ConLeche.Env}

/-- **Prop proof irrelevance at `ofNames ks`** (`notProofC_ml` with the level restricted to
`MaxS`; the level step is `levelFalse_maxS`). -/
theorem notProofCP_ml (hEC : EnvCorr E B (LvCtx.ofNames ks) env) (hO : Open E B (LvCtx.ofNames ks) env)
    {d : Nat} {w : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {x A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hΓ : CtxOK E B (LvCtx.ofNames ks) Γ tys) (hfw : FvTys tys d w) (hx : TrX B (LvCtx.ofNames ks) d d w x)
    (hxA : E[Γ] ⊢ x : A) (hnp : NotProofCP env d w) : ¬ E[Γ] ⊢ A : .prop := by
  intro hAp
  have hE := hEC.wf
  have hΓw := hΓ.wf
  obtain ⟨ta, tta, u, hI₁, hI₂, hR, hmu, hu0⟩ := hnp
  obtain ⟨t', htr, hft, hxt⟩ := infer_ml hEC hO hI₁ Γ tys hΓ hfw x hx (fun _ => ⟨A, hxA⟩)
    (fun h => by cases h)
  obtain ⟨k₀, ht'k⟩ := Defeq.regular hxt
  obtain ⟨tt', htr₂, hft₂, ht't⟩ := infer_ml hEC hO hI₂ Γ tys hΓ hft t' htr (fun _ => ⟨_, ht'k⟩)
    (fun h => by cases h)
  obtain ⟨k₁, htt'k⟩ := Defeq.regular ht't
  obtain ⟨s, hs, hfs, htts⟩ := red_ml hEC hO hR Γ tys hΓ hft₂ tt' (.sort k₁) htr₂ htt'k
  obtain ⟨l, hl, rfl⟩ := hs.sort_inv
  have h1 : E[Γ] ⊢ t' : .sort l := (TypeEq.ofDefEq htts).conv ht't
  have hAt : E[Γ] ⊢ A ≡ t' typ := Defeq.uniqTy hE hΓw hxA hxt
  obtain ⟨k, hAtk⟩ := TypeEq.sort_uniq hE hΓw hAt
  have hk0 : k = .zero :=
    conv_sort_inj hE hΓw (Defeq.uniqTy hE hΓw hAtk.left hAp)
  subst hk0
  have hl0 : l = .zero := conv_sort_inj hE hΓw (Defeq.uniqTy hE hΓw h1 hAtk.right)
  exact levelFalse_maxS ks hmu maxS_zero hl (rfl : TrL (LvCtx.ofNames ks) .zero = some .zero) hu0 hl0

/-- **Soundness of a refutation derivation without `imax` at every level context `ofNames ks`**:
the translations of two terms with such a derivation are convertible at no type. -/
theorem algNeqP_sound (hEC : EnvCorr E B (LvCtx.ofNames ks) env) (hO : Open E B (LvCtx.ofNames ks) env)
    (hS : NeqStepsP E B ks env) {d : Nat} {a b : CExpr} (h : AlgNeqP env d a b) :
    ∀ {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr} {x y : Expr ζ (LvCtx.ofNames ks).ℓ d},
      CtxOK E B (LvCtx.ofNames ks) Γ tys → FvTys tys d a → FvTys tys d b → TrX B (LvCtx.ofNames ks) d d a x →
      TrX B (LvCtx.ofNames ks) d d b y → ∀ A, ¬ E[Γ] ⊢ x ≡ y : A := by
  have hE := hEC.wf
  induction h with
  | ty hIa hIb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    have hΓw := hΓ.wf
    obtain ⟨ta', htra, hfta, hxta⟩ := infer_ml hEC hO hIa Γ tys hΓ hfa x hx
      (fun _ => ⟨A, hxy.left⟩) (fun h => by cases h)
    obtain ⟨tb', htrb, hftb, hytb⟩ := infer_ml hEC hO hIb Γ tys hΓ hfb y hy
      (fun _ => ⟨A, hxy.right⟩) (fun h => by cases h)
    have h1 : E[Γ] ⊢ ta' ≡ A typ := Defeq.uniqTy hE hΓw hxta hxy.left
    have h2 : E[Γ] ⊢ A ≡ tb' typ := Defeq.uniqTy hE hΓw hxy.right hytb
    obtain ⟨k, hk⟩ := TypeEq.sort_uniq hE hΓw (h1.trans h2)
    exact ih hΓ hfta hftb htra htrb _ hk
  | sort hwa hwb hmu hmv hne =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', -, -, hxx', -, hx'y'⟩ := red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨l, hl, rfl⟩ := hx'.sort_inv
    obtain ⟨m, hm, rfl⟩ := hy'.sort_inv
    have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hxx'.right.sort_inv
    exact levelFalse_maxS ks hmu hmv hl hm hne (conv_sort_inj hE hΓ.wf (TypeEq.ofDefEq (hA.conv hx'y')))
  | sortPi hwa hwb =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', -, -, hxx', -, hx'y'⟩ := red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨l, -, rfl⟩ := hx'.sort_inv
    obtain ⟨A₂, b₂, -, -, rfl⟩ := hy'.forallE_inv
    have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hxx'.right.sort_inv
    exact conv_sort_forallE hE hΓ.wf (TypeEq.ofDefEq (hA.conv hx'y'))
  | piSort hwa hwb =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', -, -, -, hyy', hx'y'⟩ := red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨A₁, b₁, -, -, rfl⟩ := hx'.forallE_inv
    obtain ⟨m, -, rfl⟩ := hy'.sort_inv
    have hA : E[Γ] ⊢ A ≡ .sort (.succ m) typ := hyy'.right.sort_inv
    exact conv_sort_forallE hE hΓ.wf (TypeEq.ofDefEq (hA.conv hx'y')).symm
  | piDom hwa hwb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨A₁, b₁, hA₁, -, rfl⟩ := hx'.forallE_inv
    obtain ⟨A₂, b₂, hA₂, -, rfl⟩ := hy'.forallE_inv
    obtain ⟨l₁, l₂, -, -, hAx⟩ := hxx'.right.forallE_ty_inv
    obtain ⟨hdom, -⟩ := conv_forallE_inj hE hΓ.wf (TypeEq.ofDefEq (hAx.conv hx'y'))
    obtain ⟨k, hdomk⟩ := TypeEq.sort_uniq hE hΓ.wf hdom
    exact ih hΓ hfa'.1 hfb'.1 hA₁ hA₂ _ hdomk
  | piBody hwa hwb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', hyy', hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨A₁, b₁, hA₁, hb₁, rfl⟩ := hx'.forallE_inv
    obtain ⟨A₂, b₂, hA₂, hb₂, rfl⟩ := hy'.forallE_inv
    obtain ⟨l₁, l₂, hA₁l, -, hAx⟩ := hxx'.right.forallE_ty_inv
    obtain ⟨m₁, m₂, hA₂m, -, -⟩ := hyy'.right.forallE_ty_inv
    obtain ⟨hdom, hcod⟩ := conv_forallE_inj hE hΓ.wf (TypeEq.ofDefEq (hAx.conv hx'y'))
    have hΓ' := hΓ.snoc hA₂ hfb'.1 ⟨_, hA₂m⟩
    obtain ⟨k', hcodk⟩ := TypeEq.sort_uniq hE (hΓ.wf.snoc ⟨_, hA₁l⟩) hcod
    have hcod2 := Defeq.snocConvTy hdom hcodk
    exact ih hΓ' (FvTys.open1 hfa'.2) (FvTys.open1 hfb'.2) (hb₁.open1 _) (hb₂.open1 _) _ hcod2
  | lamDom hwa hwb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', -, -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    cases hx' with
    | lam hA₁ hb₁ =>
      cases hy' with
      | lam hA₂ hb₂ =>
        obtain ⟨B₁, -, hAA, -⟩ := conv_lam_inj hE hΓ.wf hx'y'
        obtain ⟨k, hAk⟩ := TypeEq.sort_uniq hE hΓ.wf hAA
        exact ih hΓ hfa'.1 hfb'.1 hA₁ hA₂ _ hAk
  | lamBody hwa hwb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', -, -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    cases hx' with
    | lam hA₁ hb₁ =>
      cases hy' with
      | lam hA₂ hb₂ =>
        obtain ⟨B₁, -, hAA, hbb⟩ := conv_lam_inj hE hΓ.wf hx'y'
        obtain ⟨k, hAk⟩ := TypeEq.sort_uniq hE hΓ.wf hAA
        have hΓ' := hΓ.snoc hA₂ hfb'.1 ⟨_, hAk.right⟩
        have hbb₂ := Defeq.snocConvTy hAA hbb
        exact ih hΓ' (FvTys.open1 hfa'.2) (FvTys.open1 hfb'.2) (hb₁.open1 _) (hb₂.open1 _) _ hbb₂
  | @etaL d a b ty₁ body₁ w hwa hwb hnl _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    cases hx' with
    | lam hA₁ hb₁ =>
      obtain ⟨B₁, -, -, hT₁⟩ := Defeq.lam_inv hxx'.right
      have hc := hT₁.conv hx'y'
      obtain ⟨_, hPi⟩ := Defeq.regular hc
      obtain ⟨⟨l₁, hA₁t⟩, -⟩ := hPi.forallE_inv
      have hΓ' := hΓ.snoc hA₁ hfa'.1 ⟨_, hA₁t⟩
      have hbody := conv_lam_app hE hΓ.wf hc
      have hfw : FvTys (extendTys tys d ty₁) (d + 1) w :=
        (hfb'.congr fun _ hi => extendTys_lt hi).mono (Nat.le_succ d)
      exact ih hΓ' (FvTys.open1 hfa'.2) ⟨hfw, Nat.lt_succ_self d, by simp [extendTys]⟩
        (hb₁.open1 ty₁) (.app hy'.wk (.fvar (Nat.lt_succ_self d) le_rfl)) _ hbody
  | @etaR d a b ty₁ body₁ w hwa hnl hwb _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', -, hyy', hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    cases hy' with
    | lam hA₁ hb₁ =>
      have hyx := hx'y'.symm
      obtain ⟨B₁, -, -, hT₁⟩ := Defeq.lam_inv hyy'.right
      have hc := hT₁.conv hyx
      obtain ⟨_, hPi⟩ := Defeq.regular hc
      obtain ⟨⟨l₁, hA₁t⟩, -⟩ := hPi.forallE_inv
      have hΓ' := hΓ.snoc hA₁ hfb'.1 ⟨_, hA₁t⟩
      have hbody := conv_lam_app hE hΓ.wf hc
      have hfw : FvTys (extendTys tys d ty₁) (d + 1) w :=
        (hfa'.congr fun _ hi => extendTys_lt hi).mono (Nat.le_succ d)
      exact ih hΓ' ⟨hfw, Nat.lt_succ_self d, by simp [extendTys]⟩ (FvTys.open1 hfb'.2)
        (.app hx'.wk (.fvar (Nat.lt_succ_self d) le_rfl)) (hb₁.open1 ty₁) _ hbody.symm
  | neVar hwa hwb hN hij =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', -, hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    rcases hS.neInj hΓ hfa' hx' hIw hnU (trX_varHead hx' trivial) (trX_varHead hy' trivial)
      hx'y' hnP with ⟨v, h1, h2⟩ | ⟨f₁, a₁, f₂, a₂, T, T', h1, h2, -, -⟩
    · cases hx'
      cases hy'
      cases h1
      cases h2
      exact hij rfl
    · cases hx'
      cases h1
  | neVarApp hwa hwb hf hN =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', -, hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    rcases hS.neInj hΓ hfa' hx' hIw hnU (trX_varHead hx' trivial) (trX_varHead hy' hf)
      hx'y' hnP with ⟨v, h1, h2⟩ | ⟨f₁, a₁, f₂, a₂, T, T', h1, h2, -, -⟩
    · cases hy'
      cases h2
    · cases hx'
      cases h1
  | neAppVar hwa hwb hf hN =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', -, hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    rcases hS.neInj hΓ hfa' hx' hIw hnU (trX_varHead hx' hf) (trX_varHead hy' trivial)
      hx'y' hnP with ⟨v, h1, h2⟩ | ⟨f₁, a₁, f₂, a₂, T, T', h1, h2, -, -⟩
    · cases hx'
      cases h1
    · cases hy'
      cases h2
  | neFn hwa hwb hf₁ hf₂ hN _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    rcases hS.neInj hΓ hfa' hx' hIw hnU (trX_varHead hx' hf₁) (trX_varHead hy' hf₂)
      hx'y' hnP with ⟨v, h1, h2⟩ | ⟨f₁', a₁', f₂', a₂', T, T', h1, h2, hff, -⟩
    · cases hx'
      cases h1
    · cases hx' with
      | app hF₁ _ =>
        cases hy' with
        | app hF₂ _ =>
          cases h1
          cases h2
          exact ih hΓ hfa'.1 hfb'.1 hF₁ hF₂ _ hff
  | neArg hwa hwb hf₁ hf₂ hN _ ih =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    rcases hS.neInj hΓ hfa' hx' hIw hnU (trX_varHead hx' hf₁) (trX_varHead hy' hf₂)
      hx'y' hnP with ⟨v, h1, h2⟩ | ⟨f₁', a₁', f₂', a₂', T, T', h1, h2, -, haa⟩
    · cases hx'
      cases h1
    · cases hx' with
      | app _ hA₁ =>
        cases hy' with
        | app _ hA₂ =>
          cases h1
          cases h2
          exact ih hΓ hfa'.2 hfb'.2 hA₁ hA₂ _ haa
  | constName hwa hwb hcc hN =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', -, hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    exact hS.constInj hΓ hx' hy' hcc (whnf_const_stuck hwa) (whnf_const_stuck hwb) hIw hnU hx'y'
      (notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp)
  | constLv hwa hwb hmu hmv hne hN =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', -, hxx', -, hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨hnp, tw, hIw, hnU⟩ := hN
    have hnP := notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp
    cases hx' with
    | const _ hB hls =>
      cases hy' with
      | const _ hB' hls' =>
        rw [hB] at hB'
        cases hB'
        exact hS.constLvInj hΓ hB hls hls' (trLs_ne_of_isEquivList ks hmu hmv hls hls' hne)
          (whnf_const_stuck hwa) hIw
          hnU hx'y' hnP
  | other hwa hwb hnp hsp hne hnc hna hnb hnd =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', hyy', hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    exact hnd (hS.otherConvP hwa hwb ⟨hΓ, hfa', hfb', hx', hy', hxx'.right, hyy'.right⟩ hx'y'
      (notProofCP_ml hEC hO hΓ hfa' hx' hxx'.right hnp) hsp hne hnc hna hnb)

/-- **The `false` direction at every level context `ofNames ks`, for the runs with a refutation
derivation without `imax`**: two terms of the bridge's image with such a derivation (the shape of a
`false` run whose level refutations have no `imax` after simplification) have translations
convertible at no type. -/
theorem isDefEqCore_false_sound_param (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) (hS : NeqStepsP E B ks env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hp : BridgePair E B (.ofNames ks) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  algNeqP_sound hEC hO hS hD hp.ctx hp.fva hp.fvb hp.tra hp.trb

end Sound

/-! ## Witnesses -/

/-- `bindsAx` binds one name. -/
theorem bindsAx_const {c : ConLeche.Name} {h : CHead ((Sigs.nil).snoc (.const .axiom 0))}
    (hB : bindsAx.const c = some h) : c = cvAx.name := by
  by_contra hc
  simp [bindsAx, extendBindsK, hc, CBinds.empty, CBinds.map] at hB

/-- **Witness of `NeqStepsP.constInj` and `NeqStepsP.constLvInj`**: both hold over `[c : Type]` at
every level context `ofNames ks` (one name is bound, and its head has no level). -/
theorem constInj_witness (ks : List ConLeche.Name) :
    (∀ {d : Nat} {c c' : ConLeche.Name} {us us' : List ConLeche.Level} {tw : CExpr}
      {Γ : Ctx _ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
      {x y A : Expr _ (LvCtx.ofNames ks).ℓ d},
      CtxOK axEnv bindsAx (.ofNames ks) Γ tys → TrX bindsAx (.ofNames ks) d d (.const c us) x →
      TrX bindsAx (.ofNames ks) d d (.const c' us') y → c ≠ c' →
      ConLeche.unfoldDefinition envAx (.const c us) = none →
      ConLeche.unfoldDefinition envAx (.const c' us') = none →
      ConLeche.RulesG.Infer envAx .io d (.const c us) tw →
      ¬ ConLeche.RulesG.UnitLike envAx d tw → axEnv[Γ] ⊢ x ≡ y : A → ¬ axEnv[Γ] ⊢ A : .prop →
      False) ∧
    (∀ {d : Nat} {c : ConLeche.Name} {us us' : List ConLeche.Level} {h : CHead _}
      {ls ls' : Fin h.nl → Level (LvCtx.ofNames ks).ℓ} {tw : CExpr}
      {Γ : Ctx _ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
      {A : Expr _ (LvCtx.ofNames ks).ℓ d},
      CtxOK axEnv bindsAx (.ofNames ks) Γ tys → bindsAx.const c = some h →
      TrLs (.ofNames ks) us h.nl = some ls → TrLs (.ofNames ks) us' h.nl = some ls' → ls ≠ ls' →
      ConLeche.unfoldDefinition envAx (.const c us) = none →
      ConLeche.RulesG.Infer envAx .io d (.const c us) tw →
      ¬ ConLeche.RulesG.UnitLike envAx d tw →
      axEnv[Γ] ⊢ (h.term ls).wkClosed ≡ (h.term ls').wkClosed : A → ¬ axEnv[Γ] ⊢ A : .prop →
      False) := by
  refine ⟨fun _ hx hy hcc _ _ _ _ _ _ => ?_, fun _ hB _ _ hne _ _ _ _ _ => ?_⟩
  · cases hx with
    | const _ hB _ =>
      cases hy with
      | const _ hB' _ => exact hcc ((bindsAx_const hB).trans (bindsAx_const hB').symm)
  · have hc := bindsAx_const hB
    subst hc
    simp [bindsAx, extendBindsK] at hB
    subst hB
    exact hne (funext fun i => i.elim0)

/-- The field `otherConvP` of `NeqStepsP` has more premises than the field `otherConv` of
`NeqSteps`, which therefore implies it. -/
theorem otherConvP_of_neqSteps {E : Env ζ} {B : CBinds ζ} {ks : List ConLeche.Name}
    {env : ConLeche.Env} (hS : NeqSteps E B (.ofNames ks) env) {d : Nat} {a b wa wb : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hwa : ConLeche.whnf .verified false env d a = .ok wa)
    (hwb : ConLeche.whnf .verified false env d b = .ok wb)
    (hp : BridgePair E B (.ofNames ks) Γ tys wa wb x y A) (hxy : E[Γ] ⊢ x ≡ y : A)
    (hnp : ¬ E[Γ] ⊢ A : .prop) (hsp : ¬ (SortOrPi wa ∧ SortOrPi wb))
    (hne : ¬ (FvarSpine wa ∧ FvarSpine wb)) (_hnc : ¬ (ConstHead wa ∧ ConstHead wb))
    (hna : ¬ IsLam wa) (hnb : ¬ IsLam wb) : ConLeche.RulesG.DefEq env d wa wb :=
  hS.otherConv hwa hwb hp hxy hnp hsp hne hna hnb

/-- **The counterexample of `not_neqSteps_param` is outside `otherConvP`**: `c.{M}` and `c.{u}`
are two constant heads. -/
theorem constHead_counterexample_param :
    ConstHead (.const nameC (List.cons (maxChain lpU (ConLeche.Level.defaultFuel + 1)) List.nil)) ∧
      ConstHead (.const nameC (List.cons (.param lpU) List.nil)) :=
  ⟨trivial, trivial⟩

/-- **The levels of the counterexample of `false_run_conv_param` are not `MaxS`**: the sort case
of `AlgNeqP` does not apply to them. -/
theorem not_maxS_levV : ¬ MaxS levV := by
  simp [MaxS, ConLeche.Level.simplify, MaxL, ConLeche.Level.combining]

/-- **Witness of `AlgNeqP`**: con-leche's `false` run on `Prop` and `Prop → Prop`
(`isDefEqCore_prop_propToProp`) has a refutation derivation without `imax`
(`AlgNeqP.sortPi`). -/
theorem algNeqP_witness :
    ConLeche.isDefEqCore .verified false ConLeche.Env.empty 0 (.sort .zero) propToPropC =
        .ok false ∧
      AlgNeqP ConLeche.Env.empty 0 (.sort .zero) propToPropC :=
  ⟨isDefEqCore_prop_propToProp,
    .sortPi (ConLeche.whnf_sort _ _ _) (whnf_forallE_id _ _ _ _)⟩

end NaturalModel.Norm
