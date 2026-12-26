import NaturalModel.EraseSim.Rel
import NaturalModel.AsmEnv

/-!
# The erasure relation `Erases` against the erasure `erG` of Metalean terms

For a Lean term `e` with translation `t` (`TrM`) and pipeline erasure `tb` (`Erases`, the erasure
relation between Lean terms and λ□ terms), `ErRel lenv tb (erG Ep t)`, where
`erG Ep = erCoreG Ep ∘ znG` erases Metalean terms at any number of universe parameters.

The induction is over `Erases`, in contexts of λ-bound variables only (`lamCtx`), for outputs
in the λ□ core (`coreOK`: no `letIn`, `case`, `proj`, `fix`, free variable, constructor with
arguments, nor `□` in head position of an application; checkable on the emitted program).
Proved cases: `bvar`, `fvar`, `lam`, `app` (heads that are not special for the translation),
`mdata`, `box`; excluded by `coreOK`: `letE`, `cases`, `proj`, `constFix`, `fixVar`, `recLet`,
`recFix`. The remaining cases are the fields of `ErasesSimOpen`, stated as the corresponding
induction step (premises of the `Erases` rule, a translation of the conclusion, induction
hypotheses for the sub-erasures where they exist).
-/

namespace NaturalModel.EraseSim

open Lean EraseProof NaturalModel.Asm NaturalModel.SetModel.Real

/-- The erasure of Metalean terms at any number of universe parameters. -/
def erG {ζ : Metalean.Sigs} (Ep : ErParams ζ) {ℓ n : Nat} (t : Metalean.Expr ζ ℓ n) : LBTerm :=
  erCoreG Ep (znG t)

theorem erG_zero {ζ : Metalean.Sigs} (Ep : ErParams ζ) {n : Nat} (t : Metalean.Expr ζ 0 n) :
    erG Ep t = er Ep t := by
  rw [erG, znG_zero, erCoreG_zero]; rfl

/-- The λ□ core on which the term lemma is proved. -/
def coreOK : LBTerm → Bool
  | .box | .bvar _ | .const _ => true
  | .lambda _ b => coreOK b
  | .app f a => !isBoxT f && coreOK f && coreOK a
  | .construct _ _ List.nil => true
  | _ => false

/-- The context of `n` λ-bound variables. -/
def lamCtx {ζ : Metalean.Sigs} {ℓ : Nat} : (n : Nat) → MLCtx ζ ℓ n
  | 0 => []
  | n + 1 => (lamCtx n).pushLam none

theorem lamCtx_entries {ζ : Metalean.Sigs} {ℓ : Nat} :
    ∀ (n : Nat), ∀ p ∈ (lamCtx (ζ := ζ) (ℓ := ℓ) n), p.1 = none ∧ ∃ v, p.2 = .vlam v
  | 0, p, hp => by simp [lamCtx] at hp
  | n + 1, p, hp => by
    simp only [lamCtx, MLCtx.pushLam, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨⟨y, d⟩, hq, rfl⟩
    · exact ⟨rfl, _, rfl⟩
    · obtain ⟨h1, v, h2⟩ := lamCtx_entries n _ hq
      simp only at h1 h2
      subst h1 h2
      exact ⟨rfl, _, rfl⟩

theorem findF_none_of {ζ : Metalean.Sigs} {ℓ n : Nat} (x : FVarId) :
    ∀ (Δ : MLCtx ζ ℓ n), (∀ p ∈ Δ, p.1 = none ∧ ∃ v, p.2 = .vlam v) → Δ.findF x = none
  | [], _ => rfl
  | ⟨y, d⟩ :: Δ, h => by
    have hy := (h ⟨y, d⟩ (List.mem_cons_self ..)).1
    simp only at hy
    subst hy
    exact findF_none_of x Δ fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lamCtx_findF {ζ : Metalean.Sigs} {ℓ : Nat} (n : Nat) (x : FVarId) :
    (lamCtx (ζ := ζ) (ℓ := ℓ) n).findF x = none :=
  findF_none_of x _ (lamCtx_entries n)

theorem MLDecl.denote_wk' {ζ : Metalean.Sigs} {ℓ n : Nat} (d : MLDecl ζ ℓ n) :
    d.wk.denote = d.denote.wk := by
  cases d <;> simp [MLDecl.wk, MLDecl.denote, Metalean.Expr.wk]

theorem findB_map_wk {ζ : Metalean.Sigs} {ℓ n : Nat} :
    ∀ (Δ : MLCtx ζ ℓ n) (i : Nat),
      MLCtx.findB (n := n + 1) (Δ.map fun p => (p.1, p.2.wk)) i =
        (MLCtx.findB Δ i).map Metalean.Expr.wk
  | [], i => rfl
  | ⟨none, d⟩ :: Δ, 0 => by simp [MLCtx.findB, MLDecl.denote_wk']
  | ⟨none, d⟩ :: Δ, i + 1 => by simpa [MLCtx.findB] using findB_map_wk Δ i
  | ⟨some y, d⟩ :: Δ, i => by simpa [MLCtx.findB] using findB_map_wk Δ i

theorem lamCtx_findB {ζ : Metalean.Sigs} {ℓ : Nat} :
    ∀ (n i : Nat) (t : Metalean.Expr ζ ℓ n), (lamCtx n).findB i = some t →
      ∃ h : i < n, t = .var ⟨n - 1 - i, by omega⟩
  | 0, i, t, h => by simp [lamCtx, MLCtx.findB] at h
  | n + 1, 0, t, h => by
    simp only [lamCtx, MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at h
    subst h
    exact ⟨by omega, by congr 1⟩
  | n + 1, i + 1, t, h => by
    simp only [lamCtx, MLCtx.pushLam, MLCtx.findB] at h
    rw [findB_map_wk] at h
    obtain ⟨t₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hi, rfl⟩ := lamCtx_findB n i t₀ h₀
    refine ⟨by omega, ?_⟩
    simp only [Metalean.Expr.wk]
    simp only [Metalean.Expr.wkFrom, Metalean.Expr.rename]
    rw [Metalean.Ren.wkFrom_of_lt _ (by simp; omega)]
    congr 1
    ext
    simp
    omega

/-- `k` occurs as a λ□ constant of a core term. -/
def HasConst (k : Kername) : LBTerm → Prop
  | .const k' => k' = k
  | .lambda _ b => HasConst k b
  | .app f a => HasConst k f ∨ HasConst k a
  | .letIn _ b c => HasConst k b ∨ HasConst k c
  | _ => False

/-- The environment relation at the λ□ constant `k`: every Lean constant with λ□ name `k` that
the translation binds to a Metalean constant `η` is related to `Ep.cst η`. -/
def GoodK {ζ : Metalean.Sigs} (B : Binds ζ) (lenv : GlobalDeclarations) (Ep : ErParams ζ)
    (k : Kername) : Prop :=
  ∀ (c : Name) {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
    toKername c = k → B c = some (.const η) → ErRel lenv (.const k) (Ep.cst η)

theorem hasConst_mkApps_head {k : Kername} :
    ∀ (l : List LBTerm) (g : LBTerm), HasConst k g → HasConst k (mkApps g l)
  | [], _, h => h
  | _ :: l, _, h => hasConst_mkApps_head l _ (.inl h)

theorem hasConst_mkApps_arg {k : Kername} :
    ∀ (l : List LBTerm) (g a : LBTerm), a ∈ l → HasConst k a → HasConst k (mkApps g l)
  | [], _, _, h, _ => by cases h
  | x :: l, g, a, h, ha => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact hasConst_mkApps_head l _ (.inr ha)
    · exact hasConst_mkApps_arg l _ a h' ha

theorem hG_ctor {ζ : Metalean.Sigs} {B : Binds ζ} {lenv : GlobalDeclarations} {Ep : ErParams ζ}
    {h : LBTerm} {as' : List LBTerm} {i : Nat} {a' : LBTerm}
    (hG : ∀ k, HasConst k (mkApps h as') → GoodK B lenv Ep k) (ha : as'[i]? = some a') :
    ∀ k, HasConst k a' → GoodK B lenv Ep k :=
  fun k hk => hG k (hasConst_mkApps_arg as' h a' (List.mem_of_getElem? ha) hk)

/-- The number of parameters of a λ□ inductive of `lenv`. -/
def npOf (lenv : GlobalDeclarations) (ind : InductiveId) : Nat :=
  match lookupInd lenv ind with
  | some (mib, _) => mib.npars
  | none => 0

/-- Constructor parameters are `□` in every constructor spine (the pipeline erases type
parameters to `□`; a per-run condition on the emitted terms). -/
inductive PB (lenv : GlobalDeclarations) : LBTerm → Prop
  | ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} :
      (∀ x ∈ args.take (npOf lenv ind), x = .box) → (∀ x ∈ args, PB lenv x) →
      PB lenv (mkApps (.construct ind c List.nil) args)
  | app {f a : LBTerm} : (∀ ind c, headOf f ≠ .construct ind c List.nil) → PB lenv f → PB lenv a →
      PB lenv (.app f a)
  | lambda {b : LBTerm} (na : BinderName) : PB lenv b → PB lenv (.lambda na b)
  | box : PB lenv .box
  | bvar (i : Nat) : PB lenv (.bvar i)
  | const (k : Kername) : PB lenv (.const k)

theorem mkApps_construct_eq_app {ind : InductiveId} {c : Nat} {args : List LBTerm} {f a : LBTerm}
    (h : mkApps (.construct ind c List.nil) args = .app f a) :
    ∃ init, args = init ++ [a] ∧ f = mkApps (.construct ind c List.nil) init := by
  rcases List.eq_nil_or_concat args with rfl | ⟨init, x, rfl⟩
  · cases h
  · rw [List.concat_eq_append, es_mkApps_snoc] at h
    cases h
    exact ⟨init, by simp, rfl⟩

theorem PB.app_inv {lenv : GlobalDeclarations} {f a : LBTerm} (h : PB lenv (.app f a)) :
    PB lenv f ∧ PB lenv a := by
  generalize he : LBTerm.app f a = t at h
  cases h with
  | @ctor ind c args hpar hargs =>
    obtain ⟨init, rfl, rfl⟩ := mkApps_construct_eq_app he.symm
    refine ⟨.ctor (fun x hx => hpar x ?_) (fun x hx => hargs x (by simp [hx])), hargs a (by simp)⟩
    rw [List.take_append]
    exact List.mem_append_left _ hx
  | app _ hf ha => cases he; exact ⟨hf, ha⟩
  | _ => cases he

theorem PB.lambda_inv {lenv : GlobalDeclarations} {na : BinderName} {b : LBTerm}
    (h : PB lenv (.lambda na b)) : PB lenv b := by
  generalize he : LBTerm.lambda na b = t at h
  cases h with
  | @ctor ind c args _ _ =>
    rcases List.eq_nil_or_concat args with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he; cases he
  | lambda _ hb => cases he; exact hb
  | _ => cases he

theorem headOf_mkApps_construct {ind : InductiveId} {c : Nat} :
    ∀ (l : List LBTerm), headOf (mkApps (.construct ind c List.nil) l) = .construct ind c List.nil := by
  intro l
  rw [headOf_mkApps]
  rfl

theorem mkApps_construct_inj {ind ind' : InductiveId} {c c' : Nat} :
    ∀ {l l' : List LBTerm}, mkApps (.construct ind c List.nil) l = mkApps (.construct ind' c' List.nil) l' →
      ind = ind' ∧ c = c' ∧ l = l' := by
  intro l
  induction l using es_rev_ind with
  | hnil =>
    intro l' h
    rcases List.eq_nil_or_concat l' with rfl | ⟨init, x, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · rw [List.concat_eq_append, es_mkApps_snoc] at h; cases h
  | hsnoc l z ih =>
    intro l' h
    rcases List.eq_nil_or_concat l' with rfl | ⟨init, x, rfl⟩
    · rw [es_mkApps_snoc] at h; cases h
    · rw [List.concat_eq_append, es_mkApps_snoc, es_mkApps_snoc] at h
      injection h with h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := ih h1
      exact ⟨rfl, rfl, by rw [h2]; simp⟩

theorem PB.spine_inv {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat} {l : List LBTerm}
    (h : PB lenv (mkApps (.construct ind c List.nil) l)) :
    (∀ x ∈ l.take (npOf lenv ind), x = .box) ∧ ∀ x ∈ l, PB lenv x := by
  generalize he : mkApps (LBTerm.construct ind c List.nil) l = t at h
  cases h with
  | ctor hpar hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj he.symm
    exact ⟨hpar, hargs⟩
  | @app f a hh _ _ =>
    exfalso
    rcases List.eq_nil_or_concat l with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he
      cases he
      exact hh ind c (headOf_mkApps_construct init)
  | _ =>
    rcases List.eq_nil_or_concat l with rfl | ⟨init, x, rfl⟩
    · cases he
    · rw [List.concat_eq_append, es_mkApps_snoc] at he; cases he

/-- The open induction steps: one field per `Erases` rule that is not proved here and not
excluded by `coreOK`, stated for the λ-only contexts of the lemma. -/
structure ErasesSimOpen {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) (Ep : ErParams ζ) : Prop where
  /-- Constants erased to λ□ constants, bound to a binding that the translation saturates (an
  inductive type, constructor, recursor or quotient constant used as a plain constant). -/
  constSpecial : ∀ {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {c : Name} {us : List Level}
    {b : MBinding ζ} {t : Metalean.Expr ζ lps.length n},
    σ.isAtom c = false → specialArity σ c = none →
    (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) → B c = some b → b.isSpecial = true →
    ErasesDeps E B σ lenv (.const (toKername c)) →
    TrM E B lps Γ' (lamCtx n) (.const c us) t → ErRel lenv (.const (toKername c)) (erG Ep t)
  /-- Applications whose head is special for the translation (the erasure
  is an application, the translation is by `TrM.special`: inductive types, constructors, recursors, quotient constants applied). -/
  special : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {f a : Expr} {f' a' : LBTerm}
    {t : Metalean.Expr ζ lps.length n},
    ¬ SpecialSpine σ f → Erases E B lps σ Γ (lamCtx n) f f' → Erases E B lps σ Γ (lamCtx n) a a' →
    SpecialHead B f → ErasesDeps E B σ lenv (.app f' a') →
    TrM E B lps Γ' (lamCtx n) (.app f a) t → coreOK (.app f' a') = true →
    ErRel lenv (.app f' a') (erG Ep t)
  /-- Constructor spines, erased to a λ□ constructor applied to the erased arguments. -/
  ctor : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {c : Name} {us : List Level}
    {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal} {iid : InductiveId}
    {t : Metalean.Expr ζ lps.length n},
    findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
    IndIdOf σ cv.induct = some iid → cv.numParams + cv.numFields ≤ as.length →
    as.length = as'.length →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Erases E B lps σ Γ (lamCtx n) a a') →
    (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesDeps E B σ lenv a' →
      PB lenv a' → ∀ Γ'' ta,
      TrM E B lps Γ'' (lamCtx n) a ta → coreOK a' = true → ErRel lenv a' (erG Ep ta)) →
    ErasesDeps E B σ lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    PB lenv (mkApps (.construct iid cv.cidx List.nil) as') →
    TrM E B lps Γ' (lamCtx n) (mkAppN (.const c us) as.toArray) t →
    coreOK (mkApps (.construct iid cv.cidx List.nil) as') = true →
    ErRel lenv (mkApps (.construct iid cv.cidx List.nil) as') (erG Ep t)
  /-- `casesOn` on a one-constructor inductive with erasable fields, reduced at erasure time:
  the pipeline's `alt □ … □ extra` against the erasure `erG` of the `casesOn` spine. -/
  casesReduced : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {e : Expr} {tb : LBTerm}
    {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ (lamCtx n) e tb →
    (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) →
    TrM E B lps Γ' (lamCtx n) e t → coreOK tb = true → ErRel lenv tb (erG Ep t)
  /-- η-expansions of special spines, the quotient constants `Quot.mk` and `Quot.lift`, and `Nat`
  literals. -/
  spine : ∀ {n : Nat} {Γ Γ' : Metalean.Ctx ζ lps.length 0 n} {e : Expr} {tb : LBTerm}
    {t : Metalean.Expr ζ lps.length n}, Erases E B lps σ Γ (lamCtx n) e tb →
    ((∃ c us, e.getAppFn = .const c us ∧ (specialArity σ c).isSome) ∨ (∃ k, e = .lit (.natVal k))) →
    TrM E B lps Γ' (lamCtx n) e t → coreOK tb = true → ErRel lenv tb (erG Ep t)

section Inversion

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem mkAppN_const_getAppFn (c : Name) (us : List Level) :
    ∀ (as : List Expr), (mkAppN (.const c us) as.toArray).getAppFn = .const c us := by
  refine es_rev_ind rfl ?_
  intro as a ih
  rw [show (as ++ [a]).toArray = as.toArray.push a by simp]
  rw [show mkAppN (Expr.const c us) (as.toArray.push a) = .app (mkAppN (.const c us) as.toArray) a
    from by simp [mkAppN]; rfl]
  simpa [Expr.getAppFn] using ih

theorem mkAppN_ne_lam {c : Name} {us : List Level} {as : List Expr} {x : Name} {A b : Expr}
    {bi : BinderInfo} : mkAppN (.const c us) as.toArray ≠ .lam x A b bi := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

theorem mkAppN_ne_bvar {c : Name} {us : List Level} {as : List Expr} {i : Nat} :
    mkAppN (.const c us) as.toArray ≠ .bvar i := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

theorem mkAppN_ne_fvar {c : Name} {us : List Level} {as : List Expr} {x : FVarId} :
    mkAppN (.const c us) as.toArray ≠ .fvar x := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

theorem mkAppN_ne_mdata {c : Name} {us : List Level} {as : List Expr} {d : MData} {e : Expr} :
    mkAppN (.const c us) as.toArray ≠ .mdata d e := by
  intro h
  have := mkAppN_const_getAppFn c us as
  rw [h] at this
  simp [Expr.getAppFn] at this

/-- A translation of an application whose head is not special is an application. -/
theorem trM_app_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Expr} {t : Metalean.Expr ζ lps.length n} (hs : ¬ SpecialHead B f)
    (h : TrM E B lps Γ Δ (.app f a) t) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  generalize he : Expr.app f a = e at h
  cases h with
  | app _ hf ha => cases he; exact ⟨_, _, rfl, hf, ha⟩
  | special hB hsp _ _ _ =>
    exfalso
    apply hs
    have hfn := congrArg Expr.getAppFn he
    rw [mkAppN_const_getAppFn] at hfn
    exact ⟨_, _, _, by simpa [Expr.getAppFn] using hfn, hB, hsp⟩
  | _ => cases he

theorem coreOK_mkApps_head : ∀ {h : LBTerm} {l : List LBTerm},
    coreOK (mkApps h l) = true → coreOK h = true
  | _, [], hc => hc
  | h, a :: l, hc => by
    have := coreOK_mkApps_head (h := .app h a) (l := l) hc
    simp only [coreOK, Bool.and_eq_true] at this
    exact this.1.2

theorem etaSpine_isSome {σ : EvalEnv} {c : Name} {us : List Level} {as : List Expr} {e : Expr}
    (h : σ.etaSpine? c us as = some e) : (specialArity σ c).isSome := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ar _ hsa
    rw [hsa]; rfl
  · cases h

end Inversion

section Main

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ}

theorem erG_var {n : Nat} (v : Fin n) :
    erG Ep (Metalean.Expr.var (ζ := ζ) (ℓ := lps.length) v) = .bvar (n - 1 - v.val) := rfl
theorem erG_app {n : Nat} (f a : Metalean.Expr ζ lps.length n) :
    erG Ep (.app f a) = .app (erG Ep f) (erG Ep a) := rfl
theorem erG_lam {n : Nat} (A : Metalean.Expr ζ lps.length n) (b : Metalean.Expr ζ lps.length (n + 1)) :
    erG Ep (.lam A b) = .lambda .anon (erG Ep b) := rfl

theorem trM_bvar_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {i : Nat} {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.bvar i) t) :
    Δ.findB i = some t := by
  generalize he : Expr.bvar i = e at h
  cases h with
  | bvar hf => cases he; exact hf
  | special => exact absurd he.symm mkAppN_ne_bvar
  | _ => cases he

theorem trM_fvar_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.fvar x) t) :
    Δ.findF x = some t := by
  generalize he : Expr.fvar x = e at h
  cases h with
  | fvar hf => cases he; exact hf
  | special => exact absurd he.symm mkAppN_ne_fvar
  | _ => cases he

theorem trM_lam_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Expr} {bi : BinderInfo} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.lam x A b bi) t) :
    ∃ A' b', t = .lam A' b' ∧ TrM E B lps (Γ.snoc A') (Δ.pushLam none) b b' := by
  generalize he : Expr.lam x A b bi = e at h
  cases h with
  | lam _ hb => cases he; exact ⟨_, _, rfl, hb⟩
  | special => exact absurd he.symm mkAppN_ne_lam
  | _ => cases he

theorem trM_mdata_inv {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {d : MData} {e : Expr} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.mdata d e) t) : TrM E B lps Γ Δ e t := by
  generalize he : Expr.mdata d e = e' at h
  cases h with
  | mdata h' => cases he; exact h'
  | special => exact absurd he.symm mkAppN_ne_mdata
  | _ => cases he

/-- **The term lemma**: the pipeline's erasure of a Lean term is related by `ErRel` to the erasure
`erG` of its translation, given the open cases. -/
theorem erases_errel (O : ErasesSimOpen E B lps σ lenv Ep) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {e : Expr} {tb : LBTerm}
    (h : Erases E B lps σ Γ (lamCtx n) e tb) (hG : ∀ k, HasConst k tb → GoodK B lenv Ep k)
    (hd : ErasesDeps E B σ lenv tb) (hp : PB lenv tb) :
    ∀ Γ' t, TrM E B lps Γ' (lamCtx n) e t → coreOK tb = true → ErRel lenv tb (erG Ep t) := by
  refine Erases.rec
    (motive_1 := fun {n} Γ Δ e tb _ => Erases E B lps σ Γ Δ e tb →
      (∀ k, HasConst k tb → GoodK B lenv Ep k) → ErasesDeps E B σ lenv tb → PB lenv tb → Δ = lamCtx n →
      ∀ Γ' t, TrM E B lps Γ' Δ e t → coreOK tb = true → ErRel lenv tb (erG Ep t))
    (motive_2 := fun _ _ _ _ _ _ => True)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h h hG hd hp rfl
  case done | alam | intro => intros; trivial
  case bvar =>
    intro n Γ Δ i _ _ _ _ hΔ Γ' t ht _
    subst hΔ
    obtain ⟨hi, rfl⟩ := lamCtx_findB n i _ (trM_bvar_inv ht)
    rw [erG_var]
    have : n - 1 - (n - 1 - i) = i := by omega
    rw [this]
    exact .bvar i
  case fvar =>
    intro n Γ Δ x _ _ _ _ hΔ Γ' t ht _
    subst hΔ
    have := trM_fvar_inv ht
    rw [lamCtx_findF] at this
    cases this
  case lam =>
    intro n Γ Δ A A' b b' x bi _ _ hEb ih _ hG hd hp hΔ Γ' t ht hc
    subst hΔ
    obtain ⟨A₀, b₀, rfl, hb⟩ := trM_lam_inv ht
    rw [erG_lam]
    cases hd with
    | lambda hd' => exact .lambda _ _ (ih hEb (fun k hk => hG k hk) hd' hp.lambda_inv rfl _ _ hb hc)
  case letE => intros; rename_i hc; simp [coreOK] at hc
  case app =>
    intro f n Γ Δ f' a a' hns hf ha ihf iha _ hG hd hp hΔ Γ' t ht hc
    subst hΔ
    by_cases hsh : SpecialHead B f
    · exact O.special hns hf ha hsh hd ht hc
    · obtain ⟨tf, ta, rfl, htf, hta⟩ := trM_app_inv hsh ht
      simp only [coreOK, Bool.and_eq_true] at hc
      rw [erG_app]
      cases hd with
      | app hdf hda =>
        exact .app (ihf hf (fun k hk => hG k (.inl hk)) hdf hp.app_inv.1 rfl _ _ htf hc.1.2)
          (iha ha (fun k hk => hG k (.inr hk)) hda hp.app_inv.2 rfl _ _ hta hc.2)
  case const =>
    intro c n Γ Δ us h₁ h₂ h₃ _ hG hd _ hΔ Γ' t ht _
    subst hΔ
    have ht0 := ht
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      exact hG _ rfl c η rfl hB
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      exact O.constSpecial h₁ h₂ h₃ hB hsp hd ht0
    | _ => cases he
  case fixVar => intros; rename_i hc; simp [coreOK] at hc
  case constFix => intros; rename_i hc; simp [coreOK] at hc
  case ctor =>
    intro c cv iid n Γ Δ us as as' h₁ h₂ h₃ h₄ h₅ h₆ ih _ hG hd hp hΔ Γ' t ht hc
    subst hΔ
    exact O.ctor h₁ h₂ h₃ h₄ h₅ h₆ (fun i a a' ha ha' hda hpa Γ'' ta hta hca =>
      ih i a a' ha ha' (h₆ i a a' ha ha') (hG_ctor hG ha') hda hpa rfl Γ'' ta hta hca) hd hp ht hc
  case cases =>
    intros; rename_i hc
    have := coreOK_mkApps_head hc
    simp [coreOK] at this
  case casesReduced =>
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    refine O.casesReduced hE ⟨_, _, _, mkAppN_const_getAppFn _ _ _, ‹_›⟩ ht hc
  case eta =>
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE (.inl ⟨_, _, mkAppN_const_getAppFn _ _ _, etaSpine_isSome ‹_›⟩) ht hc
  case proj => intros; rename_i hc; simp [coreOK] at hc
  case litZero =>
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE (.inr ⟨0, rfl⟩) ht hc
  case litSucc =>
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE (.inr ⟨_, rfl⟩) ht hc
  case quotMk =>
    intro c qv n Γ Δ a a' us α r extra extra' h₁ h₂
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE
      (.inl ⟨_, _, mkAppN_const_getAppFn _ _ _, by simp [specialArity, h₁, h₂, quotEvalArity]⟩) ht hc
  case quotLift =>
    intro c qv n Γ Δ f f' q q' us α r β hh extra extra' h₁ h₂
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE
      (.inl ⟨_, _, mkAppN_const_getAppFn _ _ _, by simp [specialArity, h₁, h₂, quotEvalArity]⟩) ht hc
  case recLet =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra mins' is' extra' h₁
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE (.inl ⟨_, _, mkAppN_const_getAppFn _ _ _, by simp [specialArity, h₁]⟩) ht hc
  case recFix =>
    intro c rv us minors F n Γ Δ maj maj' ps ms mins is extra ws is' extra' h₁
    intros; rename_i hE _ _ _ hΔ Γ' t ht hc
    subst hΔ
    exact O.spine hE (.inl ⟨_, _, mkAppN_const_getAppFn _ _ _, by simp [specialArity, h₁]⟩) ht hc
  case mdata =>
    intro n Γ Δ e e' d h₁ ih _ hG hd hp hΔ Γ' t ht hc
    exact ih h₁ hG hd hp hΔ _ _ (trM_mdata_inv ht) hc
  case box => intros; exact .box _

end Main

end NaturalModel.EraseSim
