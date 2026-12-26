import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2Flat
import MetaleanExt.Compat.Typing.Inversion

/-!
# Recursors at sorts with recursive fields

`recr_recSort_valid`: recursors with a motive not into `Prop` at the sorts of a block of level
other than `0` without indices, without structure constructor, whose recursive fields have arity
`0` (`RecSort`: `Nat`, `List α`, binary trees, mutual blocks of such sorts) are valid.

The major's relation at the block (`IndEl`) is an inductive predicate; the proof is by induction
on it (`recr_recSort_rel`), simultaneously for every sort of the block. At a constructor the
recursor reduces (ι) to its minor applied to the ordinary fields, the recursive fields and the
induction hypotheses, which are the recursors on the recursive fields. The minor's case type is a
Π over three telescopes (ordinary fields, recursive fields, induction hypotheses; `Ctx.pi` of an
appended telescope, `ctx_pi_append`), so its applications are related in three stages
(`TyB2.apps_rel` for the ordinary fields, `TyB2.apps_ofTypes_rel` for the two telescopes of
independent types): the recursive fields are related at the inductive types of their target sorts
(the `IndEl` premise of the constructor case, and their conversion, from the induction hypothesis);
the induction hypotheses are related at the motive applied to the recursive fields (the induction
hypothesis). The conversion of the two majors, which the relation needs at the subterms, is proved
in the same induction (constructor congruence, `ctor_congr`).
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

/-! ## Recursive fields of arity `0` -/

theorem ctx_eq_nil_of_eq {ℓ a : Nat} (T : Ctx ζ ℓ a a) : T = .nil :=
  eq_of_heq (Tele.heq_nil T le_rfl)

/-- The ι-recursor of a recursive field of arity `0` is a recursor on the field. -/
theorem recField_iotaIH_zero {ℓ n nfields arity : Nat} {ι : IndSig} {target : Fin ι.nsorts}
    (fd : RecField ζ ι nfields arity target) (h : arity = 0) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (σ : Subst ζ ℓ (ι.nparams + nfields) n) (r : Expr ζ ℓ n) :
    ∃ is, fd.iotaIH η ls l ps ms mins σ r = .recr η target ls l ps ms mins is r := by
  subst h
  refine ⟨fd.instantiatedIndices ls σ, ?_⟩
  unfold RecField.iotaIH
  rw [ctx_eq_nil_of_eq (fd.instantiatedTelescope ls σ)]
  rfl

/-- The induction hypothesis of a recursive field of arity `0` is the motive at the field. -/
theorem recField_ihType_zero {ℓ n nfields arity : Nat} {ι : IndSig} {target : Fin ι.nsorts}
    (fd : RecField ζ ι nfields arity target) (h : arity = 0) (ls : Fin ι.nlevels → Level ℓ)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (σ : Subst ζ ℓ (ι.nparams + nfields) n) (r : Expr ζ ℓ n) :
    ∃ is : Fin (ι.nindices target) → Expr ζ ℓ n,
      fd.ihType ls ms σ r = Inductive.motiveResult (ms target) is r := by
  subst h
  refine ⟨fd.instantiatedIndices ls σ, ?_⟩
  unfold RecField.ihType
  rw [ctx_eq_nil_of_eq (fd.instantiatedTelescope ls σ)]
  rfl

/-- The type of a recursive field of arity `0` at a sort without indices. -/
theorem recField_instantiatedType_zero {ℓ n nfields arity : Nat} {ι : IndSig}
    {target : Fin ι.nsorts} (fd : RecField ζ ι nfields arity target) (h : arity = 0)
    (hi : ι.nindices target = 0) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (σ : Subst ζ ℓ (ι.nparams + nfields) n) :
    fd.instantiatedType η ls ps σ = .ind η target ls ps fun i => (Fin.cast hi i).elim0 := by
  obtain ⟨is, h'⟩ := fd.instantiatedType_of_arity_eq_zero h η ls ps σ
  rw [h']
  congr 1
  funext i
  exact (Fin.cast hi i).elim0

/-- A motive's result at a sort without indices is an application. -/
theorem motiveResult_noIdx {ℓ n k : Nat} (hk : k = 0) (M : Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n)
    (x : Expr ζ ℓ n) : Inductive.motiveResult M is x = .app M x := by
  subst hk
  simp [Inductive.motiveResult, Expr.apps]

/-! ## Telescopes -/

theorem ctx_pi_append {ℓ a b c : Nat} (B : Expr ζ ℓ c) (Γ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b c) :
    Ctx.pi B (Γ ++ Δ) = Ctx.pi (Ctx.pi B Δ) Γ :=
  Tele.foldr_append _ _ _ _

section
variable {E : Env ζ} (hE : EnvWF E)
include hE
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

/-- **Applications along a telescope of independent types.** -/
theorem TyB2.apps_ofTypes_rel (hΔ : E[Δ] ⊢ ok) {k : Nat} (types : Fin k → Expr ζ 0 m) {K : Nat}
    (B : Expr ζ 0 (m + k)) {P : Expr ζ 0 m → Expr ζ 0 m → Prop}
    (h : TyB2 E K Δ (Ctx.pi B (Ctx.ofTypes types)) P) {f f' : Expr ζ 0 m} (hf : P f f')
    (args args' : Fin k → Expr ζ 0 m)
    (hargs : ∀ j, ∃ (K' : Nat) (Q : Expr ζ 0 m → Expr ζ 0 m → Prop),
      TyB2 E K' Δ (types j) Q ∧ Q (args j) (args' j)) :
    ∃ R, TyB2 E K Δ (B.subst (Fin.append Subst.id args)) R ∧
      R (f.apps args) (f'.apps args') := by
  refine TyB2.apps_rel hE hΔ _ B h hf args args' fun j => ?_
  obtain ⟨K', Q, hQ, hq⟩ := hargs j
  refine ⟨K', Q, ?_, hq⟩
  rw [Ctx.entry_ofTypes, Expr.wkN_subst_append, Expr.subst_id]
  exact hQ

end

/-! ## The case type in three telescopes -/

/-- The case type of a constructor: a Π over the ordinary fields, the recursive fields and the
induction hypotheses. -/
theorem caseFnType_split {ℓ n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    I.caseFnType η ls ps ms s c =
      Ctx.pi (Ctx.pi (Ctx.pi (I.caseType η ls ps ms s c) ((I.ctors s c).ihTele ls ps ms))
          ((I.ctors s c).recursiveFieldTele η ls (fun i => (ps i).wkN (ι.ctors s c).nfields)
            (Expr.boundVars n (ι.ctors s c).nfields 0)))
        ((I.ctors s c).ordinaryFieldTele η ls ps) := by
  unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele
  rw [ctx_pi_append, ctx_pi_append]

/-- The recursive fields' types, instantiated by the ordinary fields: the inductive types of the
target sorts. -/
theorem recTele_type_subst {n : Nat} {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hrs : RecSort I)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) (j : Fin (ι.ctors s c).nrecFields) :
    (((I.ctors s c).recursive (j.castLE le_rfl)).instantiatedType η ls
        (fun i => (ps i).wkN (ι.ctors s c).nfields)
        (Fin.append (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0))).subst (Fin.append Subst.id fds) =
      .ind η ((ι.ctors s c).recursiveTarget j) ls ps fun i => (Fin.cast (hrs.1 _) i).elim0 := by
  rw [recField_instantiatedType_zero _ (hrs.2.1 s c _) (hrs.1 _)]
  simp only [Expr.subst]
  congr 1
  · funext i
    rw [Expr.wkN_subst_append, Expr.subst_id]
  · funext i
    exact (Fin.cast (hrs.1 _) i).elim0

/-- The induction hypotheses' types, instantiated by the ordinary and the recursive fields: the
motive at the recursive fields. -/
theorem ihTele_type_subst {n : Nat} {ι : IndSig} (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hrs : RecSort I)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (rfs : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) (j : Fin (ι.ctors s c).nrecFields) :
    ((I.ctors s c).ihType ls ps ms j).subst (Fin.append (Fin.append Subst.id fds) rfs) =
      .app (ms ((ι.ctors s c).recursiveTarget j)) (rfs j) := by
  unfold Ctor.ihType Ctor.ihTypeWith
  obtain ⟨is, h⟩ := recField_ihType_zero ((I.ctors s c).recursive j) (hrs.2.1 s c j) ls
    (fun s' => ((ms s').wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
    (Fin.append (CtorSig.fieldParams (ι.ctors s c) ps) (CtorSig.fieldOrdinary (ι.ctors s c)))
    (CtorSig.fieldRecursive (ι.ctors s c) j)
  rw [h, motiveResult_noIdx (hrs.1 _)]
  simp only [Expr.subst, Expr.wkN_subst_append, Expr.subst_id, CtorSig.fieldRecursive]
  rw [Fin.append_right]

/-- The case type, instantiated by the fields and the induction hypotheses: the motive at the
constructor. -/
theorem caseType_subst_all {n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hi : ι.nindices s = 0) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (rfs ihs : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) :
    (I.caseType η ls ps ms s c).subst (Fin.append (Fin.append (Fin.append Subst.id fds) rfs) ihs) =
      .app (ms s) (.ctor η s c ls ps fds rfs) := by
  unfold Inductive.caseType
  rw [motiveResult_noIdx hi]
  simp only [Expr.subst, Expr.wkN_subst_append, Expr.subst_id, CtorSig.caseParams,
    CtorSig.fieldParams, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, CtorSig.caseRecursive,
    CtorSig.fieldRecursive, Fin.append_right]

/-- The ι-reduct at a constructor of a `RecSort` block: the minor applied to the fields, the
recursive fields and the recursors on the recursive fields. -/
theorem iotaRhs_recSort {n : Nat} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hrs : RecSort I)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (rfs : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) :
    I.iotaRhs η ls l ps ms mins s c fds rfs =
      (((mins s c).apps fds).apps rfs).apps fun f =>
        .recr η ((ι.ctors s c).recursiveTarget f) ls l ps ms mins
          (fun i => (Fin.cast (hrs.1 _) i).elim0) (rfs f) := by
  unfold Inductive.iotaRhs Inductive.iotaIHs
  congr 1
  funext f
  obtain ⟨is, h⟩ := recField_iotaIH_zero ((I.ctors s c).recursive f) (hrs.2.1 s c f) η ls l ps
    ms mins (Fin.append ps fds) (rfs f)
  rw [h]
  congr 1
  funext i
  exact (Fin.cast (hrs.1 _) i).elim0

/-! ## Constructors -/

/-- Constructor congruence. -/
theorem ctor_congr {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n}
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f : fieldTy E η s c ls ps₁ fds₁ f)
    (hrfs : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) :
    E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) := by
  have hB := (hE.entryWF η).block
  have his := fun i => (hB.ctors s c).targetIndex_congr hB.params i hps hfds
  have hordinary := fun f =>
    (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hfds g)
  have hrecursive := fun f => (hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hfds
  exact Defeq.ctorDF hps hfds hrfs hordinary (fun f => (hrecursive f).choose_spec)
    (Defeq.indDF hps his)

/-- A constructor of a `RecSort` block typed at `ind η s ls ps is`: its recursive fields have the
inductive types of their target sorts at the parameters `ps`, and it is `≡` to the constructor
with the parameters `ps`. -/
theorem ctor_recSort_defeq {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hrs : RecSort (E.get η).block)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hX : E[Γ] ⊢ .ctor η s c ls ps' fds recFds : .ind η s ls ps is) :
    (∀ f, E[Γ] ⊢ recFds f : .ind η ((ι.ctors s c).recursiveTarget f) ls ps
      fun i => (Fin.cast (hrs.1 _) i).elim0) ∧
    E[Γ] ⊢ .ctor η s c ls ps' fds recFds ≡ .ctor η s c ls ps fds recFds : .ind η s ls ps is := by
  have hi := hrs.1 s
  have ⟨psc, fdsc, rfsc, hpsc, hfdsc, hrfsc, _, htc⟩ := Defeq.ctor_inv hX
  have ⟨_, htc_typed⟩ := htc.sort_uniq hE hΓ
  have hindSelf := Defeq.indDF (E := E) (η := η) (s := s) (ls := ls) (is₁ := is) (is₂ := is) hps
    (fun i => (Fin.cast hi i).elim0)
  obtain ⟨-, hpsInj, -⟩ := (htc_typed.retype hE hΓ hindSelf).ind_inj hE hΓ
  have hpsc' p := (hpsInj p).retype hE hΓ (hps p)
  have hpp : ∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType ls ps p := fun p =>
    (hpsc' p).trans ((hpsc p).retype hE hΓ (hpsc' p).right)
  have hcp : ∀ p, E[Γ] ⊢ psc p ≡ ps p : (E.get η).block.paramType ls psc p := fun p =>
    (hpsc' p).symm.retype hE hΓ (hpsc p).left
  have hB := (hE.entryWF η).block
  have hfld : ∀ f, E[Γ] ⊢ fds f ≡ fds f : fieldTy E η s c ls ps fds f := by
    intro f
    have hc := (hB.ctors s c).ordinaryFieldExpr_congr (fds₁ := fdsc) (fds₂ := fds) hB.params f
      hcp (fun g _ => hfdsc g)
    exact Defeq.defeqDF hc (hfdsc f).right
  have hrty : ∀ f, E[Γ] ⊢ recFds f : .ind η ((ι.ctors s c).recursiveTarget f) ls ps
      fun i => (Fin.cast (hrs.1 _) i).elim0 := by
    intro f
    have h1 := (hrfsc f).right
    rw [recField_instantiatedType_zero _ (hrs.2.1 s c f) (hrs.1 _)] at h1
    exact Defeq.defeqDF (Defeq.indDF hcp (fun i => (Fin.cast (hrs.1 _) i).elim0)) h1
  have hrr : ∀ f, E[Γ] ⊢ recFds f ≡ recFds f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds) := by
    intro f
    rw [recField_instantiatedType_zero _ (hrs.2.1 s c f) (hrs.1 _)]
    exact hrty f
  refine ⟨hrty, ?_⟩
  have hctor := ctor_congr hE hpp hfld hrr
  have heq : ((E.get η).block.ctors s c).targetIndex ls ps fds = is :=
    funext fun i => (Fin.cast hi i).elim0
  rw [heq] at hctor
  exact hctor.symm

/-! ## The recursor on related majors -/

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

/-- **The recursors of a `RecSort` block on majors related at the block** (`IndEl`), at every
sort, by induction on `IndEl`: at a constructor, ι and the minor's relation at its case type in
three stages (ordinary fields, recursive fields, induction hypotheses); at comparable neutrals,
reflection. -/
theorem recr_recSort_rel {m : Nat} {Δ : Ctx ζ 0 0 m} (hΔ : E[Δ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps ps' : Fin ι.nparams → Expr ζ 0 m} {ms ms' : Fin ι.nsorts → Expr ζ 0 m}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 m}
    (hrs : RecSort (E.get η).block) (hal : (E.get η).block.RecAllowed l)
    (e1 : ∀ q, E[Δ] ⊢ ps q ≡ ps' q : (E.get η).block.paramType ls ps q)
    (e2 : ∀ s, E[Δ] ⊢ ms s ≡ ms' s : (E.get η).block.motiveType η ls ps l s)
    (e3 : ∀ s c, E[Δ] ⊢ mins s c ≡ mins' s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hms : ∀ s, ∃ (K : Nat) (P : Expr ζ 0 m → Expr ζ 0 m → Prop),
      TyB2 E K Δ ((E.get η).block.motiveType η ls ps l s) P ∧ P (ms s) (ms' s))
    (hmins : ∀ s c, ∃ (K : Nat) (P : Expr ζ 0 m → Expr ζ 0 m → Prop),
      TyB2 E K Δ ((E.get η).block.caseFnType η ls ps ms s c) P ∧ P (mins s c) (mins' s c))
    {Kq : Nat} {PF : FRel ζ ι m}
    (hF : ∀ s c f (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 m), PreRel PF s c fds fds f →
      TyB2 E Kq Δ (fieldTy E η s c ls ps fds f) (PF s c fds f))
    (hQ : ∀ s, TyB2 E Kq Δ (.ind η s ls ps fun i => (Fin.cast (hrs.1 s) i).elim0)
      fun t t' => E[Δ] ⊢ t ≡ t' : .ind η s ls ps (fun i => (Fin.cast (hrs.1 s) i).elim0) ∧
        IndEl E Δ η ls PF s t t') :
    ∀ {s : Fin ι.nsorts} {t t' : Expr ζ 0 m}, IndEl E Δ η ls PF s t t' →
      E[Δ] ⊢ t ≡ t' : .ind η s ls ps (fun i => (Fin.cast (hrs.1 s) i).elim0) →
      ∃ R, TyB2 E (lev l) Δ (.app (ms s) t) R ∧
        R (.recr η s ls l ps ms mins (fun i => (Fin.cast (hrs.1 s) i).elim0) t)
          (.recr η s ls l ps' ms' mins' (fun i => (Fin.cast (hrs.1 s) i).elim0) t') := by
  have hstk : ∀ {s : Fin ι.nsorts} (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 m),
      StuckMin E η s ls mins := fun _ c h => (hrs.2.2 _ c h).elim
  -- the motives at their Π-types, related to the right ones and to themselves
  have hmot : ∀ s, ∃ (K : Nat) (P : Expr ζ 0 m → Expr ζ 0 m → Prop),
      TyB2 E K Δ (.forallE (.ind η s ls ps fun i => (Fin.cast (hrs.1 s) i).elim0) (.sort l)) P ∧
        P (ms s) (ms' s) ∧ P (ms s) (ms s) := fun s => by
    obtain ⟨K, P, hP, hp⟩ := hms s
    rw [motiveType_noIdx _ _ _ _ _ _ (hrs.1 s)] at hP
    exact ⟨K, P, hP, hp, TyB2.trans hE hP hΔ hp (TyB2.symm hE hP hΔ hp)⟩
  -- the motive at related elements
  have happ : ∀ (s : Fin ι.nsorts) (M : Expr ζ 0 m) {t t' : Expr ζ 0 m},
      (∃ (K : Nat) (P : Expr ζ 0 m → Expr ζ 0 m → Prop),
        TyB2 E K Δ (.forallE (.ind η s ls ps fun i => (Fin.cast (hrs.1 s) i).elim0) (.sort l)) P ∧
          P (ms s) M) →
      E[Δ] ⊢ t ≡ t' : .ind η s ls ps (fun i => (Fin.cast (hrs.1 s) i).elim0) →
      IndEl E Δ η ls PF s t t' →
      E[Δ] ⊢ .app (ms s) t ≡ .app M t' : .sort l ∧
        ∃ P', TyB2 E (lev l) Δ (.app (ms s) t) P' ∧ TyB2 E (lev l) Δ (.app M t') P' := by
    intro s M t t' ⟨K, P, hP, hp⟩ htt hI
    have h := TyB2.app_rel hE hΔ hP hp (hQ s) ⟨htt, hI⟩
      (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
    obtain ⟨hTT, hUn, -⟩ := h
    exact ⟨hTT, hUn.at_id hΔ⟩
  -- the recursors are `≡`
  have hDR : ∀ (s : Fin ι.nsorts) {t t' : Expr ζ 0 m},
      E[Δ] ⊢ t ≡ t' : .ind η s ls ps (fun i => (Fin.cast (hrs.1 s) i).elim0) →
      IndEl E Δ η ls PF s t t' →
      E[Δ] ⊢ .recr η s ls l ps ms mins (fun i => (Fin.cast (hrs.1 s) i).elim0) t ≡
        .recr η s ls l ps' ms' mins' (fun i => (Fin.cast (hrs.1 s) i).elim0) t' :
          .app (ms s) t := by
    intro s t t' htt hI
    obtain ⟨K, P, hP, hp, -⟩ := hmot s
    have e6 := (happ s (ms' s) ⟨K, P, hP, hp⟩ htt hI).1
    have D := Defeq.recrDF (is₁ := fun i => (Fin.cast (hrs.1 s) i).elim0)
      (is₂ := fun i => (Fin.cast (hrs.1 s) i).elim0) hal e1 e2 e3
      (fun i => (Fin.cast (hrs.1 s) i).elim0) htt
      (by rw [motiveResult_noIdx (hrs.1 s), motiveResult_noIdx (hrs.1 s)]; exact e6)
    rwa [motiveResult_noIdx (hrs.1 s)] at D
  intro s t t' hI
  induction hI with
  | @ctor s t t' c qs₁ qs₂ fds fds' rfs rfs' h1 h2 hff hfr hcv hrI ih =>
    intro htt
    have hIt : IndEl E Δ η ls PF s t t' := .ctor h1 h2 hff hfr hcv hrI
    have DR := hDR s htt hIt
    have hM₁c := WHRedXS.defeq hE hΔ h1 htt.left
    have hM₂c := WHRedXS.defeq hE hΔ h2 htt.right
    obtain ⟨hr1, hX1⟩ := ctor_recSort_defeq hE hΔ hrs (fun q => (e1 q).left) hM₁c.right
    -- the recursive fields, `≡` at their inductive types
    have hrr : ∀ f, E[Δ] ⊢ rfs f ≡ rfs' f : .ind η ((ι.ctors s c).recursiveTarget f) ls ps
        fun i => (Fin.cast (hrs.1 _) i).elim0 := fun f => by
      obtain ⟨A, hA⟩ := hcv f
      exact (Defeq.uniqTy hE hΔ hA.left (hr1 f)).conv hA
    -- the minor at its case type, in three stages
    obtain ⟨Kc, Pc, hPc, hmc⟩ := hmins s c
    rw [caseFnType_split] at hPc
    obtain ⟨R₁, hR₁, hr₁⟩ := TyB2.apps_rel hE hΔ _ _ hPc hmc fds fds' fun j => by
      refine ⟨Kq, _, ?_, hfr j⟩
      rw [entry_fieldTele_subst]
      exact hF s c j fds (fun g _ => hff g)
    rw [Ctx.pi_subst] at hR₁
    simp only [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.ofTypes_substN] at hR₁
    obtain ⟨R₂, hR₂, hr₂⟩ := TyB2.apps_ofTypes_rel hE hΔ _ _ hR₁ hr₁ rfs rfs' fun j => by
      refine ⟨Kq, fun t t' => E[Δ] ⊢ t ≡ t' : .ind η ((ι.ctors s c).recursiveTarget j) ls ps
        (fun i => (Fin.cast (hrs.1 _) i).elim0) ∧
          IndEl E Δ η ls PF ((ι.ctors s c).recursiveTarget j) t t', ?_, hrr j, hrI j⟩
      rw [recTele_type_subst _ _ _ _ _ _ hrs]
      exact hQ _
    rw [Expr.subst_subst, liftN_comp_append, Ctx.pi_subst] at hR₂
    simp only [Ctor.ihTele, Ctx.ofTypes_substN] at hR₂
    obtain ⟨R₃, hR₃, hr₃⟩ := TyB2.apps_ofTypes_rel hE hΔ _ _ hR₂ hr₂
      (fun f => .recr η ((ι.ctors s c).recursiveTarget f) ls l ps ms mins
        (fun i => (Fin.cast (hrs.1 _) i).elim0) (rfs f))
      (fun f => .recr η ((ι.ctors s c).recursiveTarget f) ls l ps' ms' mins'
        (fun i => (Fin.cast (hrs.1 _) i).elim0) (rfs' f)) fun j => by
      obtain ⟨R, hR, hr⟩ := ih j (hrr j)
      refine ⟨lev l, R, ?_, hr⟩
      rw [ihTele_type_subst _ _ _ _ _ _ hrs]
      exact hR
    rw [Expr.subst_subst, liftN_comp_append, caseType_subst_all _ _ _ _ _ _ _ (hrs.1 s)] at hR₃
    -- the motive at the major and at the constructor with the parameters `ps`
    have hXI : IndEl E Δ η ls PF s t (.ctor η s c ls ps fds rfs) :=
      .ctor h1 .refl hff hff (fun f => ⟨_, hr1 f⟩) fun f => by
        have hq : E[Δ] ⊢ rfs f ≡ rfs' f : .ind η ((ι.ctors s c).recursiveTarget f) ls ps
            (fun i => (Fin.cast (hrs.1 _) i).elim0) ∧
            IndEl E Δ η ls PF ((ι.ctors s c).recursiveTarget f) (rfs f) (rfs' f) := ⟨hrr f, hrI f⟩
        exact (TyB2.trans hE (hQ _) hΔ hq (TyB2.symm hE (hQ _) hΔ hq)).2
    obtain ⟨K, P, hP, -, hpp⟩ := hmot s
    obtain ⟨-, P', hP1, hP2⟩ := happ s (ms s) ⟨K, P, hP, hpp⟩ (hM₁c.trans hX1) hXI
    have eR₃ : R₃ = P' := TyB2.det_eq hE hR₃ hP2 hΔ
    subst eR₃
    rw [← iotaRhs_recSort _ _ _ _ _ _ _ _ _ hrs, ← iotaRhs_recSort _ _ _ _ _ _ _ _ _ hrs] at hr₃
    exact ⟨R₃, hP1, TyB2.head2 hE hP1 hΔ ((WHRedXS.recr ⟨hstk _, c.pos⟩ h1).tail .iota) DR.left
      ((WHRedXS.recr ⟨hstk _, c.pos⟩ h2).tail .iota) DR.right hr₃⟩
  | @ne s t t' hn =>
    intro htt
    have hIt : IndEl E Δ η ls PF s t t' := .ne hn
    obtain ⟨K, P, hP, hp, hpp⟩ := hmot s
    obtain ⟨-, P', hP1, -⟩ := happ s (ms s) ⟨K, P, hP, hpp⟩ htt hIt
    exact ⟨P', hP1, TyB2.reflect hE hP1 hΔ (hDR s htt hIt)
      (NeRX.recr hE hΔ (hstk _) (hstk _) (fun q => ⟨_, e1 q⟩) (fun s => ⟨_, e2 s⟩)
        (fun s c => ⟨_, e3 s c⟩) (fun i => (Fin.cast (hrs.1 s) i).elim0) htt hn)⟩

end

/-- **Recursors at the sorts of a `RecSort` block** (no indices, recursive fields of arity `0`,
no structure constructor: `Nat`, `List α`, trees, mutual blocks of such sorts), of level other
than `0`, are valid for a motive not into `Prop`: by `recr_recSort_rel` at the related majors,
with the relations of the block's sorts taken from the relation at the major's type (one field
relation for every sort of the block). -/
theorem recr_recSort_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hrs : RecSort (E₀.get η).block)
    (hl : (E₀.get η).block.level{ls} ≠ .zero)
    (hal : (E₀.get η).block.RecAllowed l)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  intro m Δ σ σ' hs
  have hi := hrs.1 s
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have hrs' : RecSort (E.get (η.map p.sigs)).block := by
    refine ⟨hrs.1, hrs.2.1, fun s c hst => ?_⟩
    rw [hblk] at hst
    exact hrs.2.2 s c ⟨hst.sort_unique, hst.ctor_unique, hst.no_indices, hst.no_recursive,
      (Inductive.largeElim_map _ _).mp hst.largeElim⟩
  have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
  have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) l s :=
    fun s => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
  have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
    fun s c => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst, Inductive.motiveResult_map, Inductive.motiveResult_subst]
    at hR ⊢
  simp only [Expr.apps_eq_self_of_zero hi] at hR
  have hIS : ∀ (τ : Subst ζ 0 n m) (js : Fin (ι.nindices s) → Expr ζ₀ 0 n),
      (fun i => ((js i).map p.sigs).subst τ) = (fun i => (Fin.cast hi i).elim0) :=
    fun _ _ => funext fun i => (Fin.cast hi i).elim0
  rw [hIS σ is₁, hIS σ' is₂]
  -- the relation of the majors' type
  obtain ⟨Kq, Q, hQ, -, hMM⟩ := ihmaj Δ σ σ' hs
  simp only [Expr.map, Expr.subst] at hQ hMM
  rw [hIS σ is₁] at hQ e5
  have hhind : ∀ s', E[Δ] ⊢ .ind (η.map p.sigs) s' ls (fun q => ((ps₁ q).map p.sigs).subst σ)
      (fun i => (Fin.cast (hrs.1 s') i).elim0) : .sort (E.get (η.map p.sigs)).block.level{ls} :=
    fun s' => Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast (hrs.1 s') i).elim0)
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero :=
      (sort_uniq hE hs.1 hTp (hhind s)).symm
    exact absurd (by rw [← hlevm]; exact hl0) hl
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | struct hst PF hps hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    exact absurd hst (hrs'.2.2 _ _)
  | ind PF hns' hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    obtain ⟨-, hIE⟩ := (hP _ _).1 hMM
    have hF0 : ∀ s' c f (fds : Fin (ι.ctors s' c).nfields → Expr ζ 0 m),
        PreRel (PF Δ Ren.id) s' c fds fds f →
        TyB2 E Kq Δ (fieldTy E (η.map p.sigs) s' c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f)
          (PF Δ Ren.id s' c fds f) := fun s' c f fds pre => by
      have := hF Δ Ren.id (TRen.id hs.1) s' c f fds pre
      simp only [ren_id_eq] at this
      rw [TyB2_eq]; exact this
    have hQs : ∀ s', TyB2 E Kq Δ (.ind (η.map p.sigs) s' ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        fun i => (Fin.cast (hrs'.1 s') i).elim0)
        fun t t' => E[Δ] ⊢ t ≡ t' : .ind (η.map p.sigs) s' ls
            (fun q => ((ps₁ q).map p.sigs).subst σ) (fun i => (Fin.cast (hrs'.1 s') i).elim0) ∧
          IndEl E Δ (η.map p.sigs) ls (PF Δ Ren.id) s' t t' := fun s' => by
      rw [TyB2_eq]
      exact .ind PF hns' hl' (hhind s') .refl hF hresp fun _ _ => Iff.rfl
    obtain ⟨R₀, hR₀, hr₀⟩ := recr_recSort_rel hE hs.1 hrs' e0 e1 e2 e3
      (fun s => by
        obtain ⟨K, P, hP, -, hp⟩ := ihms s Δ σ σ' hs
        simp only [Inductive.motiveType_map, Inductive.motiveType_subst] at hP
        rw [← hblk] at hP
        exact ⟨K, P, hP, hp⟩)
      (fun s c => by
        obtain ⟨K, P, hP, -, hp⟩ := ihmins s c Δ σ σ' hs
        simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hP
        rw [← hblk] at hP
        exact ⟨K, P, hP, hp⟩)
      hF0 hQs hIE e5
    have eR : R = R₀ := TyB2.det_eq hE hR hR₀ hs.1
    subst eR
    exact hr₀

end NaturalModel.Norm
