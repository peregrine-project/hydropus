import CLAccept.Carve.FvTys
import CLAccept.Carve.MathlibBase

/-!
# The statement of the translation

One motive per con-leche relation (`ConLeche/Rules/Rel.lean`), each a statement about the
Metalean translations of the relation's arguments, in a Metalean context `Γ` that corresponds to
the checker's opened variables (`CtxOK`). They follow the checker-soundness statements of
MetaRocq's PCUIC safe checker (`infer_sound`, `check_sound`, the conversion soundness of
`isconv`), read for Metalean's typed judgement:

* `InferML g d e t` — inference synthesises: if `e` translates to `x`, then `t` translates to `t'`
  and `E[Γ] ⊢ x : t'`. At the io grade (Lean's `infer_only`) the premise `∃ X, E[Γ] ⊢ x : X` is
  added: the io lane skips the argument, domain and value checks, so its result is the type of a
  term already known to be typed (uniqueness of types, `Defeq.uniqTy`, supplies the rest). At the
  full grade the premise `WPT` is added: the translation's projections are at their majors'
  parameters (every translation of a term without projections, and every typed one, has it).
* `RedML d e e'` — subject reduction of the checker's reduction: a typed `x` is
  definitionally equal, at its type, to the translation of the reduct.
* `DefEqML d a b` — conversion is sound for typed terms: two typed translations are equal at the
  type of the first, *or both are proofs*. The second disjunct is con-leche's proof irrelevance
  (`DefEq.proofIrrel`), which compares two proofs without comparing their propositions: from
  `a ≡ b` with `a : P`, `b : Q` Metalean concludes nothing unless `P ≡ Q`; the disjunct is
  carried until a use site provides the type equality (`ConvOK.typed`).
* `DefEqLamsML`, `DefEqExpandML`, `DefEqListML` — the same for λ-telescopes, η-expanded pairs and
  argument lists; `UnitLikeML d T` — any two inhabitants of the translation of `T` are equal
  (at every well-typed substitution of the context).
* `CertsFML` — the full-grade telescope certificate: the arguments are typed along the telescope.
* `UnitFieldsML` — the fields of a unit-like structure's telescope are propositions or
  unit-like (`FieldsOK`, `UnitK`).
* The guards `FormerSort`, `IotaCase`, `IotaCaseS`, `GuardRows`, `ProjGuard` have the motive `True`
  (they only select a branch of ι and of the projection rule, which are hypotheses, the fields
  of `Open`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF)
open ConLeche.RulesG

variable {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : ConLeche.Env)

/-- The context correspondence at depth `d`: `Γ` is well formed, and the checker's `fvar i`
carries `tys i`, whose translation is `Γ.get i`. -/
structure CtxOK {d : Nat} (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr) : Prop where
  wf : E[Γ] ⊢ ok
  ty : ∀ i (hi : i < d), TrX B lps d d (tys i) (Γ.get ⟨i, hi⟩)
  fv : ∀ i, i < d → FvTys tys d (tys i)

/-- `x` is a proof: its type is a proposition. -/
def IsProof {n : Nat} (Γ : Ctx ζ lps.ℓ 0 n) (x : Expr ζ lps.ℓ n) : Prop :=
  ∃ P, E[Γ] ⊢ x : P ∧ E[Γ] ⊢ P : .prop

/-- The conclusion of conversion soundness. -/
def ConvOK {n : Nat} (Γ : Ctx ζ lps.ℓ 0 n) (x y A : Expr ζ lps.ℓ n) : Prop :=
  E[Γ] ⊢ x ≡ y : A ∨ (IsProof E lps Γ x ∧ IsProof E lps Γ y)

/-- Arguments typed along a telescope (the conclusion of `CertsF`). -/
def ArgsOK {n : Nat} (Γ : Ctx ζ lps.ℓ 0 n) :
    Expr ζ lps.ℓ n → List (Expr ζ lps.ℓ n) → Prop
  | _, [] => True
  | T, a :: as => ∃ dom body, T = .forallE dom body ∧ E[Γ] ⊢ a : dom ∧ ArgsOK Γ (body.inst a) as

/-- **The full-grade premise**: the translation's projections are at the
parameters of their majors' types. `TrX.proj` admits every level and parameter vector, and a
projection term (the structure's recursor) at other parameters is ill-typed, so the full grade,
which asks no typing of the translation, asks this. It holds for every translation of a term
without projections (`noProj`) and of a typed translation (`typed`), and follows the formers of
`TrX` with the binders opened as `InferML` opens them; at a projection the major is typed at the
inductive node of the projection's levels and parameters, as `TypedExt` asks of `TrM.projStruct`
(`proof/EraseProof/Spec.lean:392-398`). -/
inductive WPT : {d : Nat} → Ctx ζ lps.ℓ 0 d → CExpr → Expr ζ lps.ℓ d → Prop
  | noProj {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {e : CExpr} {x : Expr ζ lps.ℓ d} :
      NoProj e → WPT Γ e x
  | typed {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {e : CExpr} {x X : Expr ζ lps.ℓ d} :
      E[Γ] ⊢ x : X → WPT Γ e x
  | app {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {f a : CExpr} {f' a' : Expr ζ lps.ℓ d} :
      WPT Γ f f' → WPT Γ a a' → WPT Γ (.app f a) (.app f' a')
  | lam {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {A b : CExpr} {A' : Expr ζ lps.ℓ d}
      {b' : Expr ζ lps.ℓ (d + 1)} :
      WPT Γ A A' → WPT (Γ.snoc A') (b.instantiate1 (.fvar d A)) b' →
      WPT Γ (.lam A b) (.lam A' b')
  | forallE {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {A b : CExpr} {A' : Expr ζ lps.ℓ d}
      {b' : Expr ζ lps.ℓ (d + 1)} :
      WPT Γ A A' → WPT (Γ.snoc A') (b.instantiate1 (.fvar d A)) b' →
      WPT Γ (.forallE A b) (.forallE A' b')
  | letE {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {T v b : CExpr} {T' v' : Expr ζ lps.ℓ d}
      {w : Expr ζ lps.ℓ (d + 1)} :
      WPT Γ T T' → WPT Γ v v' → WPT Γ (b.instantiate1 v) (w.inst v') →
      WPT Γ (.letE T v b) (.letE T' v' w)
  | proj {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {S : CName} {i : Nat} {e : CExpr} {h : SHead ζ}
      {ls : Fin h.ι.nlevels → Metalean.Level lps.ℓ} {ps : Fin h.ι.nparams → Expr ζ lps.ℓ d}
      {is : Fin (h.ι.nindices h.s) → Expr ζ lps.ℓ d} {m : Expr ζ lps.ℓ d}
      (hi : i < (h.ι.ctors h.s h.c).nfields) :
      B.proj S = some h → E[Γ] ⊢ m : .ind h.η h.s ls ps is →
      WPT Γ (.proj S i e) (h.hst.projTerm h.η ls ps ⟨i, hi⟩ m)

/-! ## The motives -/

def RedML (d : Nat) (e e' : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d e →
    ∀ (x T : Expr ζ lps.ℓ d), TrX B lps d d e x → E[Γ] ⊢ x : T →
      ∃ x', TrX B lps d d e' x' ∧ FvTys tys d e' ∧ E[Γ] ⊢ x ≡ x' : T

def DefEqML (d : Nat) (a b : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys →
    FvTys tys d a → FvTys tys d b →
    ∀ (x y A A' : Expr ζ lps.ℓ d), TrX B lps d d a x → TrX B lps d d b y →
      E[Γ] ⊢ x : A → E[Γ] ⊢ y : A' → ConvOK E lps Γ x y A

def DefEqLamsML (d : Nat) (a b : CExpr) : Prop := DefEqML E B lps d a b

def DefEqExpandML (d : Nat) (a b T : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys →
    FvTys tys d a → FvTys tys d b → FvTys tys d T →
    ∀ (x y T' : Expr ζ lps.ℓ d), TrX B lps d d a x → TrX B lps d d b y →
      TrX B lps d d T T' → E[Γ] ⊢ x : T' → E[Γ] ⊢ y : T' → ConvOK E lps Γ x y T'

/-- Unit-likeness, closed under substitution: at every well-typed substitution `σ`
into a context `Δ`, any two inhabitants of the substituted translation are equal. The closure is
what the unit-like structures need: a field's unit-likeness is derived over the opened field
telescope and used at the projections of an inhabitant. -/
def UnitLikeML (d : Nat) (T : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d T →
    ∀ (T' : Expr ζ lps.ℓ d), TrX B lps d d T T' → E[Γ] ⊢ T' typ →
      ∀ {m : Nat} (Δ : Ctx ζ lps.ℓ 0 m) (σ : Subst ζ lps.ℓ d m), E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ →
        ∀ x y, E[Δ] ⊢ x : T'.subst σ → E[Δ] ⊢ y : T'.subst σ → E[Δ] ⊢ x ≡ y : T'.subst σ

/-- A Metalean type whose inhabitants are equal at every well-typed substitution. -/
def UnitK {d : Nat} (Γ : Ctx ζ lps.ℓ 0 d) (D : Expr ζ lps.ℓ d) : Prop :=
  ∀ {m : Nat} (Δ : Ctx ζ lps.ℓ 0 m) (σ : Subst ζ lps.ℓ d m), E[Δ] ⊢ ok → E[Δ] ⊢ σ ⊣ Γ →
    ∀ x y, E[Δ] ⊢ x : D.subst σ → E[Δ] ⊢ y : D.subst σ → E[Δ] ⊢ x ≡ y : D.subst σ

/-- The first `n` binders of a Π-telescope have domains that are propositions or unit-like. -/
def FieldsOK : {d : Nat} → Ctx ζ lps.ℓ 0 d → Expr ζ lps.ℓ d → Nat → Prop
  | _, _, _, 0 => True
  | _, Γ, t, n + 1 => ∃ D Bd, t = .forallE D Bd ∧ (E[Γ] ⊢ D : .prop ∨ UnitK E lps Γ D) ∧
      FieldsOK (Γ.snoc D) Bd n

/-- The motive of `UnitFields`: the translation of the telescope has fields that are
propositions or unit-like. -/
def UnitFieldsML (d : Nat) (tele : CExpr) (n : Nat) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d tele →
    ∀ (tele' : Expr ζ lps.ℓ d), TrX B lps d d tele tele' → E[Γ] ⊢ tele' typ →
      FieldsOK E lps Γ tele' n

def InferML (g : Grade) (d : Nat) (e t : CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d e →
    ∀ (x : Expr ζ lps.ℓ d), TrX B lps d d e x → (g = .io → ∃ X, E[Γ] ⊢ x : X) →
      (g = .full → WPT E B lps Γ e x) →
      ∃ t', TrX B lps d d t t' ∧ FvTys tys d t ∧ E[Γ] ⊢ x : t'

def CertsFML (d : Nat) (T : CExpr) (args : List CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys → FvTys tys d T →
    (∀ a ∈ args, FvTys tys d a) →
    ∀ (T' : Expr ζ lps.ℓ d) (args' : List (Expr ζ lps.ℓ d)),
      TrX B lps d d T T' → E[Γ] ⊢ T' typ → List.Forall₂ (TrX B lps d d) args args' →
        List.Forall₂ (WPT E B lps Γ) args args' → ArgsOK E lps Γ T' args'

def DefEqListML (d : Nat) (as bs : List CExpr) : Prop :=
  ∀ (Γ : Ctx ζ lps.ℓ 0 d) (tys : Nat → CExpr), CtxOK E B lps Γ tys →
    (∀ a ∈ as, FvTys tys d a) → (∀ b ∈ bs, FvTys tys d b) →
    ∀ (xs ys : List (Expr ζ lps.ℓ d)), List.Forall₂ (TrX B lps d d) as xs →
      List.Forall₂ (TrX B lps d d) bs ys →
      List.Forall₂ (fun x y => ∀ A A', E[Γ] ⊢ x : A → E[Γ] ⊢ y : A' → ConvOK E lps Γ x y A) xs ys

/-! ## The environment -/

/-- The type the checker infers for a literal. -/
def litType : ConLeche.Literal → CExpr
  | .natVal _ => .const ConLeche.natName []
  | .strVal _ => .const ConLeche.stringName []

/-- The environment correspondence: each constant's head is typed at the translation of the
con-leche type, and each definition's head unfolds, in Metalean, to the translation of its
value, and each literal's translation is typed at the translation of its type. Stated at the
level instantiation the checker uses (`instantiateLevelParams`). -/
structure EnvCorr : Prop where
  wf : Metalean.EnvWF E
  dom : ∀ {c : CName} {h : CHead ζ}, B.const c = some h → ∃ ci, env.find? c = some ci
  const : ∀ {c : CName} {us : List CLevel} {ci : ConLeche.ConstantInfo} {h : CHead ζ}
      {ls : Fin h.nl → Metalean.Level lps.ℓ},
      env.find? c = some ci → B.const c = some h → TrLs lps us h.nl = some ls →
      us.length = ci.toConstantVal.levelParams.length →
      ∃ T, TrX B lps 0 0 (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us) T ∧ E[.nil] ⊢ h.term ls : T
  delta : ∀ {c : CName} {us : List CLevel} {cv : ConLeche.ConstantVal} {value : CExpr}
      {hints : ConLeche.ReducibilityHint} {h : CHead ζ}
      {ls : Fin h.nl → Metalean.Level lps.ℓ},
      env.find? c = some (.defnInfo cv value hints) → B.const c = some h →
      TrLs lps us h.nl = some ls → us.length = cv.levelParams.length →
      ∃ V T, TrX B lps 0 0 (value.instantiateLevelParams cv.levelParams us) V ∧
        E[.nil] ⊢ h.term ls ≡ V : T
  lit : ∀ {l : ConLeche.Literal} {h : LitHead ζ}, B.lit l = some h →
      ∃ T, TrX B lps 0 0 (litType l) T ∧ E[.nil] ⊢ h.term : T

end CLAccept
