import NaturalModel.Norm.Norm4DupAx

/-!
# Faithful bindings

The `false` direction of con-leche's conversion check is false over bindings that identify two
con-leche constants (`false_run_conv_dup`) or translate a con-leche axiom to a Metalean structure
(`false_run_conv_UA`); `CLAccept.EnvCorr` excludes neither. This file states the missing
condition as a decidable check with a soundness lemma.

* A **head code** (`HCode`) is read off the Metalean term a binding denotes at its level
  parameters (`headCode`): a constant with the head's position in the signature list, or the
  head of its body under λ-binders, for an inductive type former with whether its sort has the
  shape of a structure (`structShape`). A binding with a constant code is a constant at every
  level vector (`headCode_const`).
* A **binding table** is a list of con-leche names with head codes. The check `faithTblB env tbl`
  asks that the names are pairwise distinct, the codes are pairwise distinct, and each code has
  the kind of its name's con-leche declaration (`kindOK`: an axiom to a Metalean axiom or opaque constant, a
  definition to a definition, a theorem to an axiom or opaque constant, an inductive type to an
  inductive type former whose structure shape is con-leche's `eta` flag, a constructor to a
  constructor, a recursor to a recursor).
* `Faithful B env`: bindings that are injective on names up to head codes and respect the kinds
  (`Faithful.inj`, `Faithful.kind`). `faithful_of_check` is the soundness lemma: a table that
  covers the bindings (`Covers B tbl`) and passes the check gives `Faithful B env`.

The two counterexamples are not faithful (`not_faithful_UA`, `not_faithful_dup`); the witness
environment `[c : Type]` is (`faithful_ax`, by evaluating the check). The soundness theorems of the
`false` direction are restated with `Faithful` as a hypothesis and the open-step structures taken
under it (`NeqStepsPF`, `NeqStepsClosedF`), so that the counterexamples, which refute the
structures, satisfy the new hypotheses only vacuously (`neqStepsPF_dup`, `neqStepsClosedF_UA`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-! ## Head codes -/

/-- The code of a Metalean head: its kind and position in the signature list (`headIdx`), the
sort of an inductive type former with its structure shape, a constructor's sort and index, a
recursor's sort; `other` for every other term. -/
inductive HCode where
  | const (kind : ConstKind) (i : Nat)
  | ind (i s : Nat) (st : Bool)
  | ctor (i s c : Nat)
  | recr (i s : Nat)
  | other
  deriving DecidableEq, Repr

/-- The position of a head in the signature list, counted from the end. -/
def headIdx : {ζ : Sigs} → {sig : Sig} → Head ζ sig → Nat
  | _, _, .here => 0
  | _, _, .there η => headIdx η + 1

/-- The sort `s` of `ι` has the shape of a Metalean structure (`Inductive.IsStructure` without
large elimination): one sort, one constructor, no index, no recursive field. -/
def structShape (ι : IndSig) (s : Fin ι.nsorts) : Bool :=
  ι.nsorts == 1 && ι.nindices s == 0 &&
    match h : ι.nctors s with
    | 1 => (ι.ctors s ⟨0, by omega⟩).nrecFields == 0
    | _ => false

/-- The head code of the body of a term under λ-binders: inductive type formers, constructors and
recursors (the translations of con-leche's inductive heads are η-expanded). -/
def bodyCode {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → HCode
  | _, .lam _ b => bodyCode b
  | _, .ind (ι := ι) η s _ _ _ => .ind (headIdx η) s.val (structShape ι s)
  | _, .ctor η s c _ _ _ _ => .ctor (headIdx η) s.val c.val
  | _, .recr η s _ _ _ _ _ _ _ => .recr (headIdx η) s.val
  | _, _ => .other

/-- The head code of a term: a constant, or the code of its body under λ-binders. -/
def termCode {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) : HCode :=
  match e with
  | .const (kind := k) η _ => .const k (headIdx η)
  | e => bodyCode e

/-- The head code of a binding, read at its level parameters. -/
def headCode {ζ : Sigs} (h : CHead ζ) : HCode :=
  termCode (h.term (ℓ := h.nl) (paramLs h.nl))

theorem bodyCode_ne_const {ζ : Sigs} {ℓ : Nat} : ∀ {n : Nat} (e : Expr ζ ℓ n) (k : ConstKind)
    (i : Nat), bodyCode e ≠ .const k i
  | _, .lam _ b, k, i => by simp only [bodyCode]; exact bodyCode_ne_const b k i
  | _, .var _, _, _ | _, .sort _, _, _ | _, .const _ _, _, _ | _, .forallE _ _, _, _
  | _, .letE _ _ _, _, _ | _, .ind _ _ _ _ _, _, _ | _, .ctor _ _ _ _ _ _ _, _, _
  | _, .recr _ _ _ _ _ _ _ _ _, _, _ | _, .quot _ _ _ _, _, _ | _, .quotMk _ _ _ _ _, _, _
  | _, .quotLift _ _ _ _ _ _ _ _ _, _, _ | _, .quotInd _ _ _ _ _ _ _, _, _
  | _, .app _ _, _, _ => by simp [bodyCode]

/-- A constant code is read off a constant. -/
theorem termCode_const {ζ : Sigs} {ℓ n : Nat} {e : Expr ζ ℓ n} {k : ConstKind} {i : Nat}
    (h : termCode e = .const k i) :
    ∃ (nl : Nat) (η : Head ζ (.const k nl)) (ls : Fin nl → Level ℓ), e = .const η ls ∧
      headIdx η = i := by
  cases e with
  | const η ls =>
    simp only [termCode, HCode.const.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, η, ls, rfl, rfl⟩
  | _ => exact absurd h (bodyCode_ne_const _ k i)

/-- **A binding with a constant code is a constant at every level vector.** -/
theorem headCode_const {ζ : Sigs} {h : CHead ζ} {k : ConstKind} {i : Nat}
    (hc : headCode h = .const k i) :
    ∃ (nl : Nat) (η : Head ζ (.const k nl)) (ls₀ : Fin nl → Level h.nl), headIdx η = i ∧
      ∀ {ℓ : Nat} (ls : Fin h.nl → Level ℓ), h.term ls = .const η fun j => (ls₀ j){ls} := by
  obtain ⟨nl, η, ls₀, he, hi⟩ := termCode_const hc
  refine ⟨nl, η, ls₀, hi, fun ls => ?_⟩
  have := h.term_inst (paramLs h.nl) ls
  rw [he, paramLs_inst] at this
  rw [← this]
  rfl

/-! ## The check -/

/-- A head code has the kind of a con-leche declaration. -/
def kindOK : ConLeche.ConstantInfo → HCode → Bool
  | .axiomInfo _, .const .axiom _ => true
  | .axiomInfo _, .const .opaque _ => true
  | .defnInfo _ _ _, .const .def _ => true
  | .thmInfo _, .const .axiom _ => true
  | .thmInfo _, .const .opaque _ => true
  | .indInfo _ caps, .ind _ _ st => caps.eta == st
  | .ctorInfo _ _ _ _, .ctor _ _ _ => true
  | .recInfo _ _ _ _ _, .recr _ _ => true
  | _, _ => false

/-- A binding table. -/
abbrev BTable := List (ConLeche.Name × HCode)

/-- **The faithfulness check** of a binding table against con-leche's environment. -/
def faithTblB (env : ConLeche.Env) (tbl : BTable) : Bool :=
  decide (tbl.map Prod.fst).Nodup && decide (tbl.map Prod.snd).Nodup &&
    tbl.all fun e => match env.find? e.1 with
      | some ci => kindOK ci e.2
      | none => false

/-- The table covers the bindings: every bound name is listed with its binding's code. -/
def Covers {ζ : Sigs} (B : CBinds ζ) (tbl : BTable) : Prop :=
  ∀ {c : ConLeche.Name} {h : CHead ζ}, B.const c = some h → (c, headCode h) ∈ tbl

/-- **Faithful bindings**: different bound names have different head codes, and each binding's
code has the kind of the name's con-leche declaration. -/
structure Faithful {ζ : Sigs} (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  inj : ∀ {c c' : ConLeche.Name} {h h' : CHead ζ}, B.const c = some h → B.const c' = some h' →
    c ≠ c' → headCode h ≠ headCode h'
  kind : ∀ {c : ConLeche.Name} {h : CHead ζ}, B.const c = some h →
    ∃ ci, env.find? c = some ci ∧ kindOK ci (headCode h) = true

/-- **Soundness of the check**: a table that covers the bindings and passes `faithTblB` gives
faithful bindings. -/
theorem faithful_of_check {ζ : Sigs} {B : CBinds ζ} {env : ConLeche.Env} {tbl : BTable}
    (hC : Covers B tbl) (hT : faithTblB env tbl = true) : Faithful B env := by
  simp only [faithTblB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
  obtain ⟨⟨hn, hc⟩, hk⟩ := hT
  refine ⟨fun {c c' h h'} hB hB' hne he => ?_, fun {c h} hB => ?_⟩
  · have hpair : ((c, headCode h) : ConLeche.Name × HCode) = (c', headCode h') :=
      (List.inj_on_of_nodup_map hc) (hC hB) (hC hB') he
    exact hne (Prod.mk.inj hpair).1
  · have := hk _ (hC hB)
    revert this
    cases hf : env.find? c with
    | none => simp
    | some ci => exact fun hok => ⟨ci, rfl, hok⟩

/-! ## The counterexamples are not faithful -/

/-- An axiom translated to Metalean's `Unit` is not faithful. -/
theorem not_faithful_UA : ¬ Faithful bindsUA envAx := by
  intro hF
  obtain ⟨ci, hf, hk⟩ := hF.kind (c := cvAx.name) (h := unitHeadUA) (by simp [bindsUA])
  rw [find_envAx] at hf
  cases hf
  revert hk
  decide

/-- Two axioms bound to one head are not faithful. -/
theorem not_faithful_dup : ¬ Faithful bindsDup envDup := by
  intro hF
  have h1 := bindsDup_D nameD1 (.inl rfl)
  have h2 := bindsDup_D nameD2 (.inr rfl)
  exact hF.inj h1 h2 nameD1_ne rfl

/-- **The witness**: the bindings of `[c : Type]` are faithful, by the check. -/
theorem faithful_ax : Faithful bindsAx envAx := by
  refine faithful_of_check (tbl := [(cvAx.name, .const .axiom 0)]) ?_ (by decide)
  intro c h hB
  have hc : c = cvAx.name := by
    by_contra hc
    simp [bindsAx, extendBindsK, hc, CBinds.map, CBinds.empty] at hB
  subst hc
  rw [bindsAx_head] at hB
  cases hB
  exact List.mem_singleton.mpr rfl

/-! ## The `false` direction over faithful bindings -/

variable {ζ : Sigs}

/-- **The open steps at a level parameter, over faithful bindings**: `NeqStepsP` where the
bindings pass the faithfulness condition. Over the counterexamples `false_run_conv_dup` and
`false_run_conv_UA`, which refute `NeqStepsP` and `NeqStepsClosed`, the condition fails
(`not_faithful_dup`, `not_faithful_UA`). -/
structure NeqStepsPF (E : Env ζ) (B : CBinds ζ) (ks : List ConLeche.Name) (env : ConLeche.Env) :
    Prop where
  steps : Faithful B env → NeqStepsP E B ks env

/-- **The open steps of partial correctness at closed levels, over faithful bindings.** -/
structure NeqStepsClosedF (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  steps : Faithful B env → NeqStepsClosed E B env

/-- **The `false` direction at a level parameter over faithful bindings**: a `false` run with a
refutation derivation without `imax` (`AlgNeqP`) refutes the conversion at every type. -/
theorem isDefEqCore_false_sound_paramF {E : Env ζ} {B : CBinds ζ} {ks : List ConLeche.Name}
    {env : ConLeche.Env} (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) (hF : Faithful B env) (hS : NeqStepsPF E B ks env)
    {d : Nat} {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hp : BridgePair E B (.ofNames ks) Γ tys a b x y A)
    (hD : AlgNeqP env d a b) : ∀ A', ¬ E[Γ] ⊢ x ≡ y : A' :=
  isDefEqCore_false_sound_param hEC hO (hS.steps hF) hp hD

/-- **Partial correctness at closed levels over faithful bindings.** -/
theorem isDefEqCore_partial_correct_closedF {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env) (hF : Faithful B env)
    (hS : NeqStepsClosedF E B env) {d : Nat} {a b : CExpr}
    {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys a b x y A) :
    (ConLeche.isDefEqCore .verified false env d a b = .ok true → E[Γ] ⊢ x ≡ y : A) ∧
      (ConLeche.isDefEqCore .verified false env d a b = .ok false → ¬ E[Γ] ⊢ x ≡ y : A) :=
  isDefEqCore_partial_correct_closed hEC hO (hS.steps hF) hp

/-- **The decision up to declines at closed levels over faithful bindings.** -/
theorem isDefEqCore_decides_or_declines_closedF {E : Env ζ} {B : CBinds ζ}
    {env : ConLeche.Env} (hEC : EnvCorr E B (.ofNames []) env) (hO : Open E B (.ofNames []) env)
    (hF : Faithful B env) (hS : NeqStepsClosedF E B env) (hT : ConLecheTermD E B (.ofNames []) env)
    {d : Nat} {a b : CExpr} {Γ : Ctx ζ (LvCtx.ofNames []).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames []).ℓ d}
    (hp : BridgePair E B (.ofNames []) Γ tys a b x y A) :
    (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
      (v = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d a b) :=
  isDefEqCore_decides_or_declines_closed hEC hO (hS.steps hF) hT hp

/-- Over two axioms bound to one head, `NeqStepsPF` holds (the bindings are not faithful), while
`NeqStepsP` fails (`not_neqStepsP_dup`). -/
theorem neqStepsPF_dup (ks : List ConLeche.Name) : NeqStepsPF axEnv bindsDup ks envDup :=
  ⟨fun hF => absurd hF not_faithful_dup⟩

/-- Over an axiom bound to `Unit`, `NeqStepsClosedF` holds (the bindings are not faithful), while
`NeqStepsClosed` fails (`not_neqStepsClosed_UA`). -/
theorem neqStepsClosedF_UA : NeqStepsClosedF unitEnv bindsUA envAx :=
  ⟨fun hF => absurd hF not_faithful_UA⟩

end NaturalModel.Norm
