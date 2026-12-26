import NaturalModel.Norm.Norm3ConLeche

/-!
# Partial correctness of con-leche's conversion check by induction on the run

Lennon-Bertrand, "What does it take to certify a conversion checker?" (FSCD 2025; arXiv
2502.15500): the answers of a conversion checker are correct on all well-typed terms (partial
correctness) by induction on the run of the algorithm, from the injectivity properties of the
type theory; termination is a separate statement. The other decomposition of the
`false` direction (completeness of the algorithm for its rules and of
the rules for the conversion) needs normalization, termination of `whnf` (satisfied by no
environment, `not_conLecheTerm`) and the completeness of con-leche's level comparison (false at a
level parameter for con-leche at the pinned version, `isEquiv_V_U`; the kernel comparison of
Lean ≥ 4.38, lean4#15198, is complete).

Here a run that answers `false` is read as a refutation derivation (`AlgNeq`): the comparison of
the two weak-head forms that the run computed, which disagree at their heads or at a subproblem.
Its soundness (`algNeq_sound`) is proved by induction on the derivation, without termination,
at every level context, for every pair of translations (no common type is assumed: a refuted pair
is convertible at no type). The steps:

* con-leche's side: a `false` run has a refutation derivation (the field `algoFalse` of
  `NeqSteps`), and a level comparison that answers `false` is sound (the field `levelFalse` of
  `NeqSteps`; at closed levels a theorem, `levelFalse_closed`). It fails for con-leche at the pinned
  version at a level parameter (`isEquiv_V_U`); the kernel comparison of Lean ≥ 4.38 (lean4#15198)
  is complete;
* Metalean's side: Prop proof irrelevance is discharged (`notProofC_ml`: a term that con-leche
  infers not to be a proof translates to a term whose type is not a proposition, from
  `infer_ml`, `red_ml` and the field `levelFalse`); the injectivity of neutral terms at types that
  are neither propositions nor unit-like (the field `neInj`: structure and unit η) and the
  remaining weak-head forms (the field `otherConv`: constants of inductive types, constructors,
  recursors, literals, projections) are named open steps, each with a witness.
-/

namespace NaturalModel.Norm

open Metalean CLAccept

variable {ζ : Sigs}

/-! ## The refutation derivation of a `false` run -/

/-- **Con-leche infers that `a` is not a proof**: the io-inferred type of `a` has an io-inferred
type that reduces to a sort whose level con-leche compares unequal to `0` (the failing test of
con-leche's proof-irrelevance check). -/
def NotProofC (env : ConLeche.Env) (d : Nat) (a : CExpr) : Prop :=
  ∃ (ta tta : CExpr) (u : ConLeche.Level), ConLeche.RulesG.Infer env .io d a ta ∧
    ConLeche.RulesG.Infer env .io d ta tta ∧ ConLeche.RulesG.Red env d tta (.sort u) ∧
    ConLeche.Level.isEquiv u .zero = some false

/-- **Con-leche classifies `w` as a neutral without η**: not a proof, and its io-inferred type is
not unit-like (the failing tests of con-leche's proof-irrelevance and unit-like checks). -/
def NeutralC (env : ConLeche.Env) (d : Nat) (w : CExpr) : Prop :=
  NotProofC env d w ∧ ∃ tw, ConLeche.RulesG.Infer env .io d w tw ∧
    ¬ ConLeche.RulesG.UnitLike env d tw

/-- **A refutation derivation** of the comparison of `a` and `b` at depth `d`: the shape of a run
of con-leche's conversion check that answers `false`. The types of the two sides disagree
(`ty`), or both sides reduce by `whnf` to weak-head forms that disagree: two sorts whose levels
con-leche compares unequal, a sort and a Π-type, two Π-types or two λ-terms at their domains or
opened bodies, a λ-term and another form at the η-expansion, two free variables applied to
arguments (neutrals without η) at their head variables, their lengths or a function or argument,
or two other weak-head forms that con-leche's rules do not relate. -/
inductive AlgNeq (env : ConLeche.Env) : Nat → CExpr → CExpr → Prop
  | ty {d : Nat} {a b ta tb : CExpr} :
      ConLeche.RulesG.Infer env .io d a ta → ConLeche.RulesG.Infer env .io d b tb →
      AlgNeq env d ta tb → AlgNeq env d a b
  | sort {d : Nat} {a b : CExpr} {u v : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.sort u) →
      ConLeche.whnf .verified false env d b = .ok (.sort v) →
      ConLeche.Level.isEquiv u v = some false → AlgNeq env d a b
  | sortPi {d : Nat} {a b ty body : CExpr} {u : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.sort u) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty body) → AlgNeq env d a b
  | piSort {d : Nat} {a b ty body : CExpr} {u : ConLeche.Level} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty body) →
      ConLeche.whnf .verified false env d b = .ok (.sort u) → AlgNeq env d a b
  | piDom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      AlgNeq env d ty₁ ty₂ → AlgNeq env d a b
  | piBody {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.forallE ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.forallE ty₂ body₂) →
      AlgNeq env (d + 1) (body₁.instantiate1 (.fvar d ty₂)) (body₂.instantiate1 (.fvar d ty₂)) →
      AlgNeq env d a b
  | lamDom {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      AlgNeq env d ty₁ ty₂ → AlgNeq env d a b
  | lamBody {d : Nat} {a b ty₁ body₁ ty₂ body₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₂ body₂) →
      AlgNeq env (d + 1) (body₁.instantiate1 (.fvar d ty₂)) (body₂.instantiate1 (.fvar d ty₂)) →
      AlgNeq env d a b
  | etaL {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.lam ty₁ body₁) →
      ConLeche.whnf .verified false env d b = .ok w → ¬ IsLam w →
      AlgNeq env (d + 1) (body₁.instantiate1 (.fvar d ty₁)) (.app w (.fvar d ty₁)) →
      AlgNeq env d a b
  | etaR {d : Nat} {a b ty₁ body₁ w : CExpr} :
      ConLeche.whnf .verified false env d a = .ok w → ¬ IsLam w →
      ConLeche.whnf .verified false env d b = .ok (.lam ty₁ body₁) →
      AlgNeq env (d + 1) (.app w (.fvar d ty₁)) (body₁.instantiate1 (.fvar d ty₁)) →
      AlgNeq env d a b
  | neVar {d i j : Nat} {a b ty₁ ty₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.fvar i ty₁) →
      ConLeche.whnf .verified false env d b = .ok (.fvar j ty₂) →
      NeutralC env d (.fvar i ty₁) → i ≠ j → AlgNeq env d a b
  | neVarApp {d i : Nat} {a b ty₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.fvar i ty₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₂ →
      NeutralC env d (.fvar i ty₁) → AlgNeq env d a b
  | neAppVar {d j : Nat} {a b f₁ a₁ ty₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.fvar j ty₂) → FvarSpine f₁ →
      NeutralC env d (.app f₁ a₁) → AlgNeq env d a b
  | neFn {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₁ → FvarSpine f₂ →
      NeutralC env d (.app f₁ a₁) → AlgNeq env d f₁ f₂ → AlgNeq env d a b
  | neArg {d : Nat} {a b f₁ a₁ f₂ a₂ : CExpr} :
      ConLeche.whnf .verified false env d a = .ok (.app f₁ a₁) →
      ConLeche.whnf .verified false env d b = .ok (.app f₂ a₂) → FvarSpine f₁ → FvarSpine f₂ →
      NeutralC env d (.app f₁ a₁) → AlgNeq env d a₁ a₂ → AlgNeq env d a b
  | other {d : Nat} {a b wa wb : CExpr} :
      ConLeche.whnf .verified false env d a = .ok wa →
      ConLeche.whnf .verified false env d b = .ok wb → NotProofC env d wa →
      ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) → ¬ IsLam wa → ¬ IsLam wb →
      ¬ ConLeche.RulesG.DefEq env d wa wb → AlgNeq env d a b

/-- **The open steps of partial correctness** (the `false` runs), at every level context. -/
structure NeqSteps (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env) : Prop where
  /-- **A `false` run has a refutation derivation** (con-leche's side, the shape of
  `defeqBody`'s `false` answers): on two terms of the bridge's image. -/
  algoFalse : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d}, BridgePair E B lps Γ tys a b x y A →
    ConLeche.isDefEqCore .verified false env d a b = .ok false → AlgNeq env d a b
  /-- **Con-leche's level comparison is sound when it answers `false`** (con-leche's side): the
  two levels have different translations. At closed levels a theorem (`levelFalse_closed`). -/
  levelFalse : ∀ {u v : ConLeche.Level} {l l' : Level lps.ℓ}, TrL lps u = some l →
    TrL lps v = some l' → ConLeche.Level.isEquiv u v = some false → l ≠ l'
  /-- **Injectivity of neutral terms at types without η** (Metalean's side; structure and unit
  η): two variables applied to arguments, convertible at a type that is not a proposition, where
  con-leche infers for the left side a type that is not unit-like, are one variable or
  applications with convertible functions and convertible arguments. -/
  neInj : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d}, CtxOK E B lps Γ tys → FvTys tys d w → TrX B lps d d w x →
    ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
    VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
      (∃ v, x = .var v ∧ y = .var v) ∨
      ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ lps.ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
        E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T'
  /-- **The other weak-head forms** (Metalean's side; the free-variable spines excluded): two outputs of `whnf`, neither a λ-term, not both sorts or Π-types, not both
  free variables applied to arguments, whose translations are convertible at a type that is not
  a proposition, are related by con-leche's rules. -/
  otherConv : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ lps.ℓ d},
    ConLeche.whnf .verified false env d a = .ok wa →
    ConLeche.whnf .verified false env d b = .ok wb →
    BridgePair E B lps Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
    ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
    ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb

/-! ## Soundness of a refutation derivation -/

section Sound

variable {E : Env ζ} {B : CBinds ζ} {lps : LvCtx} {env : ConLeche.Env}

/-- `whnf` on both sides of a convertible pair: the reducts translate to a convertible pair. -/
theorem red_both (hEC : EnvCorr E B lps env) (hO : Open E B lps env) {d : Nat} {a b wa wb : CExpr}
    {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hΓ : CtxOK E B lps Γ tys) (hfa : FvTys tys d a) (hfb : FvTys tys d b)
    (hx : TrX B lps d d a x) (hy : TrX B lps d d b y) (hxy : E[Γ] ⊢ x ≡ y : A)
    (hwa : ConLeche.whnf .verified false env d a = .ok wa)
    (hwb : ConLeche.whnf .verified false env d b = .ok wb) :
    ∃ x' y', TrX B lps d d wa x' ∧ TrX B lps d d wb y' ∧ FvTys tys d wa ∧ FvTys tys d wb ∧
      E[Γ] ⊢ x ≡ x' : A ∧ E[Γ] ⊢ y ≡ y' : A ∧ E[Γ] ⊢ x' ≡ y' : A := by
  obtain ⟨x', hx', hfa', hxx'⟩ :=
    red_ml hEC hO (ConLeche.RulesG.whnf_bridge hwa) Γ tys hΓ hfa x A hx hxy.left
  obtain ⟨y', hy', hfb', hyy'⟩ :=
    red_ml hEC hO (ConLeche.RulesG.whnf_bridge hwb) Γ tys hΓ hfb y A hy hxy.right
  exact ⟨x', y', hx', hy', hfa', hfb', hxx', hyy', (hxx'.symm.trans hxy).trans hyy'⟩

/-- **Prop proof irrelevance, discharged**: a term that con-leche infers not to be a proof
(`NotProofC`) translates to a term whose type is not a proposition. From the soundness of
con-leche's inference and reduction (`infer_ml`, `red_ml`), the uniqueness of types, the
injectivity of sorts and the soundness of `false` level comparisons. -/
theorem notProofC_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hL : ∀ {u v : ConLeche.Level} {l l' : Level lps.ℓ}, TrL lps u = some l →
      TrL lps v = some l' → ConLeche.Level.isEquiv u v = some false → l ≠ l')
    {d : Nat} {w : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x A : Expr ζ lps.ℓ d}
    (hΓ : CtxOK E B lps Γ tys) (hfw : FvTys tys d w) (hx : TrX B lps d d w x)
    (hxA : E[Γ] ⊢ x : A) (hnp : NotProofC env d w) : ¬ E[Γ] ⊢ A : .prop := by
  intro hAp
  have hE := hEC.wf
  have hΓw := hΓ.wf
  obtain ⟨ta, tta, u, hI₁, hI₂, hR, hu0⟩ := hnp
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
  exact hL hl (rfl : TrL lps .zero = some .zero) hu0 hl0

/-- **Soundness of a refutation derivation** (Lennon-Bertrand's partial correctness, by induction
on the run): the translations of two terms with a refutation derivation are convertible at no
type. No termination, every level context. -/
theorem algNeq_sound (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) {d : Nat} {a b : CExpr} (h : AlgNeq env d a b) :
    ∀ {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y : Expr ζ lps.ℓ d},
      CtxOK E B lps Γ tys → FvTys tys d a → FvTys tys d b → TrX B lps d d a x →
      TrX B lps d d b y → ∀ A, ¬ E[Γ] ⊢ x ≡ y : A := by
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
  | sort hwa hwb hne =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', -, -, hxx', -, hx'y'⟩ := red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    obtain ⟨l, hl, rfl⟩ := hx'.sort_inv
    obtain ⟨m, hm, rfl⟩ := hy'.sort_inv
    have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hxx'.right.sort_inv
    exact hS.levelFalse hl hm hne (conv_sort_inj hE hΓ.wf (TypeEq.ofDefEq (hA.conv hx'y')))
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
    have hnP := notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp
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
    have hnP := notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp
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
    have hnP := notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp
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
    have hnP := notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp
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
    have hnP := notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp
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
  | other hwa hwb hnp hsp hne hna hnb hnd =>
    intro Γ tys x y hΓ hfa hfb hx hy A hxy
    obtain ⟨x', y', hx', hy', hfa', hfb', hxx', hyy', hx'y'⟩ :=
      red_both hEC hO hΓ hfa hfb hx hy hxy hwa hwb
    exact hnd (hS.otherConv hwa hwb ⟨hΓ, hfa', hfb', hx', hy', hxx'.right, hyy'.right⟩ hx'y'
      (notProofC_ml hEC hO hS.levelFalse hΓ hfa' hx' hxx'.right hnp) hsp hne hna hnb)

/-- **The `false` runs, for all well-typed terms**: a run that returns `false` on two translations
typed at one type refutes their conversion at every type. No termination hypothesis, every level
context. (A derivation of this direction from termination of con-leche's check, satisfied by no
environment, and completeness of con-leche's rules, refuted at a level parameter, has
unsatisfiable hypotheses.) -/
theorem isDefEqCore_false_sound_all (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d} (hp : BridgePair E B lps Γ tys a b x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d a b = .ok false) :
    ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  algNeq_sound hEC hO hS (hS.algoFalse hp hrun) hp.ctx hp.fva hp.fvb hp.tra hp.trb

/-- **(i) Partial correctness of con-leche's conversion check for all well-typed terms** of the
bridge's image, at every level context, without termination: a `true` run proves the conversion,
a `false` run refutes it. -/
theorem isDefEqCore_partial_correct_all (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d} (hp : BridgePair E B lps Γ tys a b x y A) :
    (ConLeche.isDefEqCore .verified false env d a b = .ok true → E[Γ] ⊢ x ≡ y : A) ∧
      (ConLeche.isDefEqCore .verified false env d a b = .ok false → ¬ E[Γ] ⊢ x ≡ y : A) :=
  ⟨isDefEqCore_true_sound hEC hO hp, fun h => isDefEqCore_false_sound_all hEC hO hS hp h A⟩

/-- **The decision of `≡` where the runs answer**, from (i) alone: on a pair whose run answers,
the answer is `true` exactly when the translations are convertible. -/
theorem isDefEqCore_decides_of_answer (hEC : EnvCorr E B lps env) (hO : Open E B lps env)
    (hS : NeqSteps E B lps env) {d : Nat} {a b : CExpr} {Γ : Ctx ζ lps.ℓ 0 d}
    {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d} (hp : BridgePair E B lps Γ tys a b x y A)
    {v : Bool} (hrun : ConLeche.isDefEqCore .verified false env d a b = .ok v) :
    (v = true ↔ E[Γ] ⊢ x ≡ y : A) := by
  cases v with
  | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hrun, fun _ => rfl⟩
  | false =>
    exact ⟨fun h => (Bool.false_ne_true h).elim,
      fun h => (isDefEqCore_false_sound_all hEC hO hS hp hrun A h).elim⟩

/-- Completeness of con-leche's rules on the other weak-head forms gives the field `otherConv` of
`NeqSteps` (whose hypotheses are stronger). -/
theorem otherConv_of_rulesCompleteSteps (hR : RulesCompleteSteps E B lps env) {d : Nat}
    {a b wa wb : CExpr} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hwa : ConLeche.whnf .verified false env d a = .ok wa)
    (hwb : ConLeche.whnf .verified false env d b = .ok wb)
    (hp : BridgePair E B lps Γ tys wa wb x y A) (hxy : E[Γ] ⊢ x ≡ y : A)
    (hnp : ¬ E[Γ] ⊢ A : .prop) (hsp : ¬ (SortOrPi wa ∧ SortOrPi wb))
    (hne : ¬ (FvarSpine wa ∧ FvarSpine wb)) (hna : ¬ IsLam wa) (hnb : ¬ IsLam wb) :
    ConLeche.RulesG.DefEq env d wa wb :=
  hR.whnfOther hwa hwb hp hxy hnp hsp (fun h => hne ⟨h.1, h.2.1⟩) hna hnb

end Sound

/-! ## The level step at closed levels -/

/-- **The field `levelFalse` of `NeqSteps` at closed levels** (a theorem): two closed levels with one translation are
compared `true` (completeness of the level comparison at closed levels), so a `false` comparison
separates the translations. -/
theorem levelFalse_closed {u v : ConLeche.Level} {l l' : Level (LvCtx.ofNames []).ℓ}
    (hu : TrL (.ofNames []) u = some l) (hv : TrL (.ofNames []) v = some l')
    (h : ConLeche.Level.isEquiv u v = some false) : l ≠ l' := by
  rintro rfl
  rw [levelComplete_closed hu hv] at h
  cases h

/-- `NeqSteps` at closed levels from the three other fields. -/
theorem neqSteps_closed {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hA : ∀ {d : Nat} {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
      {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}, BridgePair E B (.ofNames []) Γ tys a b x y A →
      ConLeche.isDefEqCore .verified false env d a b = .ok false → AlgNeq env d a b)
    (hN : ∀ {d : Nat} {w tw : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
      {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}, CtxOK E B (.ofNames []) Γ tys → FvTys tys d w →
      TrX B (.ofNames []) d d w x →
      ConLeche.RulesG.Infer env .io d w tw → ¬ ConLeche.RulesG.UnitLike env d tw →
      VarHead x → VarHead y → E[Γ] ⊢ x ≡ y : A → ¬ E[Γ] ⊢ A : .prop →
        (∃ v, x = .var v ∧ y = .var v) ∨
        ∃ (f₁ a₁ f₂ a₂ T T' : Expr ζ (LvCtx.ofNames []).ℓ d), x = .app f₁ a₁ ∧ y = .app f₂ a₂ ∧
          E[Γ] ⊢ f₁ ≡ f₂ : T ∧ E[Γ] ⊢ a₁ ≡ a₂ : T')
    (hO : ∀ {d : Nat} {a b wa wb : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d}
      {tys : Nat → CExpr} {x y A : Expr ζ (LvCtx.ofNames []).ℓ d},
      ConLeche.whnf .verified false env d a = .ok wa →
      ConLeche.whnf .verified false env d b = .ok wb →
      BridgePair E B (.ofNames []) Γ tys wa wb x y A → E[Γ] ⊢ x ≡ y : A →
      ¬ E[Γ] ⊢ A : .prop → ¬ (SortOrPi wa ∧ SortOrPi wb) → ¬ (FvarSpine wa ∧ FvarSpine wb) →
      ¬ IsLam wa → ¬ IsLam wb → ConLeche.RulesG.DefEq env d wa wb) :
    NeqSteps E B (.ofNames []) env :=
  ⟨hA, levelFalse_closed, hN, hO⟩

/-! ## Witnesses -/

/-- A reduction of con-leche's rules from a sort ends at that sort. -/
theorem red_sort_eq {env : ConLeche.Env} {d : Nat} {e e' : CExpr}
    (h : ConLeche.RulesG.Red env d e e') : ∀ {u : ConLeche.Level}, e = .sort u → e' = .sort u := by
  refine ConLeche.RulesG.Red.rec
    (motive_1 := fun _ e e' _ => ∀ {u : ConLeche.Level}, e = .sort u → e' = .sort u)
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True) (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ => True) (motive_9 := fun _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ => True) (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True) (motive_13 := fun _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals
    intros
    first
    | trivial
    | (subst_vars; simp_all [ConLeche.unfoldDefinition, ConLeche.Expr.getAppFn]; done)
    | (subst_vars
       (repeat cases ‹ConLeche.RulesG.Infer _ .io _ (ConLeche.Expr.sort _) _›)
       have h1 := ‹∀ {u : ConLeche.Level}, ConLeche.Expr.sort _ = ConLeche.Expr.sort u →
         _ = ConLeche.Expr.sort u› rfl
       subst h1
       simp_all [ConLeche.Expr.getAppFn])

/-- A sort is not unit-like. -/
theorem not_unitLike_sort {env : ConLeche.Env} {d : Nat} {u : ConLeche.Level} :
    ¬ ConLeche.RulesG.UnitLike env d (.sort u) := by
  intro h
  cases h with
  | pi hr _ => cases red_sort_eq hr rfl
  | struct hr hs _ =>
    rw [red_sort_eq hr rfl] at hs
    cases hs

/-- **Witness of the field `levelFalse` of `NeqSteps`**: `1` and `0` (closed), compared `false`, have different
translations (`levelFalse_closed`). -/
theorem levelFalse_witness :
    TrL (.ofNames []) (.succ .zero : ConLeche.Level) = some (.succ .zero : Level 0) ∧
      TrL (.ofNames []) (.zero : ConLeche.Level) = some (.zero : Level 0) ∧
      ConLeche.Level.isEquiv (.succ .zero) .zero = some false ∧
      (.succ .zero : Level 0) ≠ .zero := by
  have h : ConLeche.Level.isEquiv (.succ .zero) .zero = some false := by
    simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify]
    rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
    simp [ConLeche.Level.leqCore, ConLeche.Level.rest]
  exact ⟨rfl, rfl, h, levelFalse_closed rfl rfl h⟩

/-- **Witness of the field `neInj` of `NeqSteps`**: its hypotheses and conclusion at a variable `P : Prop`
compared with itself (con-leche infers `Prop`, which is not unit-like; `Prop` is not a
proposition). -/
theorem neInj_witness :
    let tys : Nat → CExpr := extendTys (fun _ => .bvar 0) 0 (.sort .zero)
    let Γ1 : Ctx .nil (LvCtx.ofNames []).ℓ 0 1 := Ctx.nil.snoc (.sort .zero)
    CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ1 tys ∧
      FvTys tys 1 (.fvar 0 (.sort .zero)) ∧
      TrX (CBinds.empty .nil) (.ofNames []) 1 1 (.fvar 0 (.sort .zero)) (.var 0) ∧
      ConLeche.RulesG.Infer ConLeche.Env.empty .io 1 (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      ¬ ConLeche.RulesG.UnitLike ConLeche.Env.empty 1 (.sort .zero) ∧
      VarHead (.var 0 : Expr .nil 0 1) ∧
      (Env.nil : Env .nil)[Γ1] ⊢ .var 0 ≡ .var 0 : .sort .zero ∧
      ¬ (Env.nil : Env .nil)[Γ1] ⊢ (.sort .zero : Expr .nil 0 1) : .prop ∧
      ∃ v : Fin 1, (.var 0 : Expr .nil 0 1) = .var v ∧ (.var 0 : Expr .nil 0 1) = .var v := by
  intro tys Γ1
  have hΓ1 : (Env.nil : Env .nil)[Γ1] ⊢ ok := .snoc .nil ⟨_, Defeq.sortDF⟩
  have hc1 : CtxOK (Env.nil : Env .nil) (CBinds.empty .nil) (.ofNames []) Γ1 tys :=
    ctxOK_nil.snoc (.sort le_rfl rfl) trivial ⟨_, Defeq.sortDF⟩
  refine ⟨hc1, ⟨by omega, rfl⟩, .fvar (by omega) le_rfl, .fvar (by omega), not_unitLike_sort,
    trivial, varProp_typed, fun h => ?_, ⟨0, rfl, rfl⟩⟩
  have h1 := conv_sort_inj .nil hΓ1 (Defeq.sort_inv h)
  exact Level.succ_ne_zero _ h1.symm

/-- **Witness of the field `otherConv` of `NeqSteps`**: its hypotheses and conclusion at the axiom
`c : Type` compared with itself over `[c : Type]`. -/
theorem otherConv_witness :
    EnvCorr axEnv bindsAx (.ofNames []) envAx ∧
    ConLeche.whnf .verified false envAx 0 (.const cvAx.name List.nil) =
      .ok (.const cvAx.name List.nil) ∧
    ∃ x : Expr ((Sigs.nil).snoc (.const .axiom 0)) (LvCtx.ofNames []).ℓ 0,
      BridgePair axEnv bindsAx (.ofNames []) (.nil : Ctx _ (LvCtx.ofNames []).ℓ 0 0)
        (fun _ => .bvar 0) (.const cvAx.name List.nil) (.const cvAx.name List.nil) x x
        (.sort (.succ .zero)) ∧
      axEnv[(.nil : Ctx _ 0 0 0)] ⊢ x ≡ x : .sort (.succ .zero) ∧
      ¬ axEnv[(.nil : Ctx _ 0 0 0)] ⊢ (.sort (.succ .zero) : Expr _ 0 0) : .prop ∧
      ¬ (SortOrPi (.const cvAx.name List.nil) ∧ SortOrPi (.const cvAx.name List.nil)) ∧
      ¬ (FvarSpine (.const cvAx.name List.nil) ∧ FvarSpine (.const cvAx.name List.nil)) ∧
      ¬ IsLam (.const cvAx.name List.nil) ∧ ¬ IsLam (.const cvAx.name List.nil) ∧
      ConLeche.RulesG.DefEq envAx 0 (.const cvAx.name List.nil) (.const cvAx.name List.nil) := by
  obtain ⟨h1, h2, x, h3, h4, h5, h6, -, h8, h9, h10⟩ := whnfOther_witness
  exact ⟨h1, h2, x, h3, h4, h5, h6, fun h => h.1, h8, h9, h10⟩

end NaturalModel.Norm
