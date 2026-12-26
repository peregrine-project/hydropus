module

public import MetaleanExt.StructSemantics.QuotSound

/-!
# Models of environments

A model of an environment is built entry by entry (`Models`): a definition has the value of its
body, an axiom or an opaque constant a valuation that is checked against its type, a quotient entry
the values of `QuotModel.quotSem`, and an inductive block the values that an interpretation of
inductive blocks (`IndInterp`) gives it. `HeadOK` collects the validity of every head; it gives
`HeadSound` (`headSound_of_ok`), and every model of a well-formed environment satisfies it
(`Models.ok`). `IndInterp` is the interface that the construction of inductive blocks implements.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ζ : Sigs} {ℓ : Nat}

variable (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) (ν : Param ℓ → Nat) in
/-- The rules of `Defeq` for inductive blocks: formation, constructors, recursors, `η` for
structures and `ι`, as in `HeadSound`. -/
structure IndRules : Prop where
  ind : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    Sound E M H ν Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E.get η).block.level{ls})
  ctor : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level ℓ},
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f :
        .sort (recFieldLevels f)) →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, Sound E M H ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) →
    Sound E M H ν Γ (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
      (.ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
      (.sort (E.get η).block.level{ls}) →
    Sound E M H ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
  recr : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {maj₁ maj₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.RecAllowed l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, E[Γ] ⊢ ms₁ t ≡ ms₂ t : (E.get η).block.motiveType η ls ps₁ l t) →
    (∀ t c, E[Γ] ⊢ mins₁ t c ≡ mins₂ t c : (E.get η).block.caseFnType η ls ps₁ ms₁ t c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l →
    (∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ t, Sound E M H ν Γ (ms₁ t) (ms₂ t) ((E.get η).block.motiveType η ls ps₁ l t)) →
    (∀ t c, Sound E M H ν Γ (mins₁ t c) (mins₂ t c)
      ((E.get η).block.caseFnType η ls ps₁ ms₁ t c)) →
    (∀ i, Sound E M H ν Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    Sound E M H ν Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    Sound E M H ν Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
    Sound E M H ν Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  etaStruct : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n}
    (h : (E.get η).block.IsStructure s c),
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ h.rebuildTerm η ls ps maj : .ind η s ls ps is →
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    Sound E M H ν Γ maj maj (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) (h.rebuildTerm η ls ps maj) (.ind η s ls ps is) →
    Sound E M H ν Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)
  iota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n},
    E[Γ] ⊢ ok → (E.get η).block.LargeElim →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    (∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t) →
    (∀ t c, E[Γ] ⊢ mins t c : (E.get η).block.caseFnType η ls ps ms t c) →
    (∀ f, E[Γ] ⊢ fds f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, E[Γ] ⊢ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) →
    E[Γ] ⊢ (E.get η).block.iotaType η ls ps ms s c fds recFds : .sort u →
    E[Γ] ⊢ (E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    E[Γ] ⊢ (E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds :
      (E.get η).block.iotaType η ls ps ms s c fds recFds →
    (∀ p, Sound E M H ν Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get η).block.motiveType η ls ps u t)) →
    (∀ t c, Sound E M H ν Γ (mins t c) (mins t c) ((E.get η).block.caseFnType η ls ps ms t c)) →
    (∀ f, Sound E M H ν Γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, Sound E M H ν Γ (recFds f) (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds) →
    Sound E M H ν Γ ((E.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((E.get η).block.iotaType η ls ps ms s c fds recFds)

theorem HeadSound.indRules {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ν : Param ℓ → Nat}
    (h : HeadSound E M H ν) : IndRules E M H ν :=
  ⟨h.ind, h.ctor, h.recr, h.etaStruct, h.iota⟩

/-- An interpretation of inductive blocks: a value for each new block (`sem`), a validity predicate
for the heads of blocks (`OK`) that gives the rules (`sound`), is stable under extension of the
environment (`there`) and holds for a new block in a sound environment (`here`), and makes a block
equal to `Eq.block` an equality (`eqValid`). -/
structure IndInterp (M : StructModel.{w}) where
  sem : ∀ {ζ : Sigs}, Env ζ → HeadSem ζ M → {ι : IndSig} → Inductive ζ ι → IndSem M ι
  OK : ∀ {ζ : Sigs}, Env ζ → HeadSem ζ M → {ι : IndSig} → Head ζ (.inductive ι) → Prop
  sound : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}, EnvWF E →
    (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), OK E H η) →
    ∀ {ℓ : Nat} (ν : Param ℓ → Nat), IndRules E M H ν
  there : ∀ {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {H : HeadSem ζ M}
    {H₂ : HeadSem (ζ.snoc sig) M}, EnvWF (E.snoc entry) → H.Extends H₂ →
    ∀ {ι : IndSig} {η : Head ζ (.inductive ι)}, OK E H η → OK (E.snoc entry) H₂ η.there
  here : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι},
    EnvWF (E.snoc (.inductive I)) → (∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E M H ν) →
    OK (E.snoc (.inductive I)) (H.snoc (sem E H I)) .here
  eqValid : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (η : Head ζ (.inductive Eq.sig)),
    EnvWF E → OK E H η → (E.get η).block = Eq.block → EqValid H η

variable {M : StructModel.{w}} (Q : QuotModel M) (Ind : IndInterp M)

variable (E : Env ζ) (H : HeadSem ζ M) in
/-- The validity of every head of `E` in `H`. -/
structure HeadOK : Prop where
  const : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ConstValid E M H η
  defn : ∀ {nl : Nat} (η : Head ζ (.const .def nl)), DefValid E M H η
  quot : ∀ η : Head ζ .quot, QuotHeadOK Q H η
  ind : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), Ind.OK E H η

variable {Q Ind}

/-- Valid heads give the head rules. -/
theorem headSound_of_ok {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E) (hok : HeadOK Q Ind E H)
    (ν : Param ℓ → Nat) : HeadSound E M H ν := by
  have R := Ind.sound hE hok.ind ν
  exact {
    const := fun hΓ _ _ => sound_const hE (hok.const _) hΓ _
    ind := R.ind
    ctor := R.ctor
    recr := R.recr
    etaStruct := R.etaStruct
    iota := R.iota
    quot := fun _ _ _ ihα ihr => sound_quot (hok.quot _) ihα ihr
    quotMk := fun _ _ _ _ ihα ihr iha => sound_quotMk (hok.quot _) ihα ihr iha
    quotLift := fun hΓ hα _ hβ _ _ _ ihα ihr ihβ ihf ihh iha =>
      sound_quotLift hE hΓ (hok.quot _) hα hβ ihα ihr ihβ ihf ihh iha
    quotInd := fun hΓ hα hr hβ _ _ _ ihα ihr ihβ ihf iha _ =>
      sound_quotInd hE hΓ (hok.quot _) hα hr hβ ihα ihr ihβ ihf iha
    quotIota := fun hΓ hα hr hβ hf _ _ ihα ihr ihβ ihf ihh iha _ ihfa =>
      sound_quotIota hE hΓ (hok.quot _)
        (Ind.eqValid _ hE (hok.ind _) (hE.eqBlock _)) hα hr hβ hf ihα ihr ihβ ihf ihh iha ihfa
    delta := fun hΓ _ _ _ ihv => sound_delta hE (hok.defn _) hΓ _ ihv }

variable (Q Ind) in
/-- `Models E H`: `H` is a model of `E`, built entry by entry. An axiom or an opaque constant
takes a valuation `val` that is checked against its type. -/
inductive Models : {ζ : Sigs} → Env ζ → HeadSem ζ M → Prop
  | nil : Models .nil (HeadSem.trivial .nil M)
  | defn {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {nl : Nat} {t e : Expr ζ nl 0} :
    Models E H → Models (E.snoc (.def t e)) (H.snoc (defSem E M H e))
  | val {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {kind : ConstKind} {nl : Nat}
    {entry : Entry ζ (.const kind nl)} (val : SigSem M (.const kind nl)) (hk : kind ≠ .def) :
    Models E H → (∀ us, M.Mem (val us) (M.decode (den E M H us .nil entry.constType Fin.elim0))) →
    Models (E.snoc entry) (H.snoc val)
  | quot {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ηeq : Head ζ (.inductive Eq.sig)} :
    Models E H → Models (E.snoc (.quot ηeq)) (H.snoc Q.quotSem)
  | ind {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι} :
    Models E H → Models (E.snoc (.inductive I)) (H.snoc (Ind.sem E H I))

theorem QuotHeadOK.there {sig : Sig} {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig) M}
    (X : H.Extends H₂) {η : Head ζ .quot} (h : QuotHeadOK Q H η) : QuotHeadOK Q H₂ η.there :=
  ⟨(X.quot η).trans h.quot, (X.quotMk η).trans h.quotMk, (X.quotLift η).trans h.quotLift,
    (X.quotInd η).trans h.quotInd⟩

/-- The validity of the old heads after one entry. -/
theorem HeadOK.there {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {H : HeadSem ζ M}
    {H₂ : HeadSem (ζ.snoc sig) M} (hE : EnvWF (E.snoc entry)) (X : H.Extends H₂)
    (hok : HeadOK Q Ind E H) :
    (∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)),
        ConstValid (E.snoc entry) M H₂ η.there) ∧
      (∀ {nl : Nat} (η : Head ζ (.const .def nl)), DefValid (E.snoc entry) M H₂ η.there) ∧
      (∀ η : Head ζ .quot, QuotHeadOK Q H₂ η.there) ∧
      (∀ {ι : IndSig} (η : Head ζ (.inductive ι)), Ind.OK (E.snoc entry) H₂ η.there) :=
  ⟨fun η => constValid_there hE X (hok.const η), fun η => defValid_there hE X (hok.defn η),
    fun η => (hok.quot η).there X, fun _ => Ind.there hE X (hok.ind _)⟩

/-- **Every model of a well-formed environment has valid heads.** -/
theorem Models.ok {E : Env ζ} {H : HeadSem ζ M} (hM : Models Q Ind E H) (hE : EnvWF E) :
    HeadOK Q Ind E H := by
  induction hM with
  | nil => exact ⟨(fun η => nomatch η), (fun η => nomatch η), (fun η => nomatch η),
      (fun η => nomatch η)⟩
  | @defn ζ E H nl t e _ ih =>
    have hE₀ := envWF_of_snoc hE
    have hok := ih hE₀
    obtain ⟨hc, hd, hq, hi⟩ := hok.there hE (H.extends_snoc _)
    refine ⟨fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | here => exact constValid_here_def hE fun us => headSound_of_ok hE₀ hok us
      | there η => exact hc η
    · cases η with
      | here => exact defValid_here hE
      | there η => exact hd η
    · cases η with
      | there η => exact hq η
    · cases η with
      | there η => exact hi η
  | @val ζ E H kind nl entry v hk _ hv ih =>
    have hE₀ := envWF_of_snoc hE
    have hok := ih hE₀
    obtain ⟨hc, hd, hq, hi⟩ := hok.there hE (H.extends_snoc _)
    refine ⟨fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | here => exact constValid_here_val rfl hE v hv
      | there η => exact hc η
    · cases η with
      | here => exact absurd rfl hk
      | there η => exact hd η
    · cases η with
      | there η => exact hq η
    · cases η with
      | there η => exact hi η
  | @quot ζ E H ηeq _ ih =>
    have hE₀ := envWF_of_snoc hE
    have hok := ih hE₀
    obtain ⟨hc, hd, hq, hi⟩ := hok.there hE (H.extends_snoc _)
    refine ⟨fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | there η => exact hc η
    · cases η with
      | there η => exact hd η
    · cases η with
      | here => exact ⟨rfl, rfl, rfl, rfl⟩
      | there η => exact hq η
    · cases η with
      | there η => exact hi η
  | @ind ζ E H ι I _ ih =>
    have hE₀ := envWF_of_snoc hE
    have hok := ih hE₀
    obtain ⟨hc, hd, hq, hi⟩ := hok.there hE (H.extends_snoc _)
    refine ⟨fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
    · cases η with
      | there η => exact hc η
    · cases η with
      | there η => exact hd η
    · cases η with
      | there η => exact hq η
    · cases η with
      | here => exact Ind.here hE fun ν => headSound_of_ok hE₀ hok ν
      | there η => exact hi η

/-- **Soundness** for a model of a well-formed environment. -/
theorem Models.soundness {E : Env ζ} {H : HeadSem ζ M} (hM : Models Q Ind E H) (hE : EnvWF E)
    (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → M.Obj) (hγ : CtxVal E M H ν Γ γ) :
    den E M H ν Γ e₁ γ = den E M H ν Γ e₂ γ ∧
      M.Mem (den E M H ν Γ e₁ γ) (M.decode (den E M H ν Γ t γ)) :=
  soundness_env M H ν hE (headSound_of_ok hE (hM.ok hE) ν) h hΓ γ hγ

end Metalean.StructSemantics
