import EraseProof.Core.Route6.Card2M
import MetaleanExt.Compat.Typing.Telescope
import MetaleanExt.Compat.Typing.Inductive

/-!
# The typing of a wrapped minor premise from a closing substitution

For a constructor whose induction hypotheses precede a field, Metalean's front end wraps the minor
premise `m` in a λ-telescope (`Frontend.wrapCase`). This file types `m` in the context `Γ` from the
typing of its wrapper in `Γ`. `wrapCase_minor_typed_subst` does this given a well-typed
substitution from `Γ` extended by the case telescope
(`Inductive.caseTele`: the ordinary fields, the recursive fields, the induction hypotheses) to `Γ`
that is the identity on `Γ`'s variables. `wrapCase_minor_typed_inh` builds the substitution binder
by binder from inhabitants of
the telescope's three segments (`caseTele_split`, `Metalean.SubstWF.append`), and
`wrapCase_minor_typed_ctor` from typings in the form of Metalean's constructor rule.

The inhabitants are then chosen for a block without indices whose recursive fields have arity zero
and in which every sort has a constructor without fields:
the recursive fields the value of a constructor without fields of their sort
(`ctor_nullary_typed`, `typed_instantiatedType_of_arity0`), the induction hypotheses the
recursor itself at those values (`recr_nullary_typed`, `typed_ihType_of_arity0`), the ordinary
fields inhabitants given as premises (`wrapCase_minor_typed_nullary`, and from the recursor node's
typing `wrapCase_minor_typed_recr`). Counterpart: none (PCUIC keeps constructor arguments in
declaration order, so no wrapper arises; MetaRocq's strengthening, `MR P/PCUICStrengthening.v`, is
not needed there).
-/

open Metalean (EnvWF Defeq)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **A wrapped minor is typed in `Γ` when the case telescope closes by a typed substitution**
(`σ` closes `Inductive.caseTele`): the wrapper's body is the minor weakened past the telescope and applied to its
variables (`lam_tele_inv`, `InstPre.appList_inv`), and Metalean's substitution lemma at `σ`
(`Defeq.substitution`) removes the three weakenings. With the identity field order the wrapper is
the minor and `σ` is not used. -/
theorem wrapCase_minor_typed_subst {ι : Metalean.IndSig}
    (I : Metalean.Inductive ζ ι) (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase I η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A)
    (σ : Metalean.Subst ζ ℓ
      (n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields) n)
    (hσ : E[Γ] ⊢ σ ⊣ (Γ ++ I.caseTele η ls ps ms t c))
    (hid : ∀ v : Metalean.Var n, σ (Metalean.Ren.wkN (ι.ctors t c).nrecFields
      (Metalean.Ren.wkN (ι.ctors t c).nrecFields (Metalean.Ren.wkN (ι.ctors t c).nfields v))) =
        .var v) :
    ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  unfold Metalean.Frontend.wrapCase at hw
  dsimp only at hw
  split at hw
  · cases hw
    exact ⟨A, h⟩
  · split at hw
    · split at hw
      · cases hw
        obtain ⟨-, B, hB⟩ := lam_tele_inv hΓ _ _ h
        rw [← EraseProof.appList_ofFn] at hB
        obtain ⟨⟨F, hF⟩, -⟩ := EraseProof.InstPre.appList_inv hB
        have hs := Metalean.Defeq.substitution hσ hF
        have he : (((minor.wkN (ι.ctors t c).nfields).wkN (ι.ctors t c).nrecFields).wkN
            (ι.ctors t c).nrecFields).subst σ = minor := by
          rw [Metalean.Expr.wkN_eq_rename, Metalean.Expr.wkN_eq_rename,
            Metalean.Expr.wkN_eq_rename, Metalean.Expr.rename_rename,
            Metalean.Expr.rename_rename, Metalean.Expr.rename_subst]
          conv => rhs; rw [← Metalean.Expr.subst_id minor]
          congr 1
          funext v
          simpa [Metalean.Subst.precomp, Metalean.Ren.comp, Metalean.Subst.id] using hid v
        rw [he] at hs
        exact ⟨_, hs⟩
      · cases hw
    · cases hw

/-- `Inductive.caseTele` as its three segments: the ordinary fields, the recursive fields, the
induction hypotheses. -/
theorem caseTele_split {ι : Metalean.IndSig}
    (I : Metalean.Inductive ζ ι) (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) :
    I.caseTele η ls ps ms t c =
      ((I.ctors t c).ordinaryFieldTele η ls ps ++
        (I.ctors t c).recursiveFieldTeleAux η ls (fun i => (ps i).wkN (ι.ctors t c).nfields)
          (Metalean.Expr.boundVars n (ι.ctors t c).nfields 0) (ι.ctors t c).nrecFields le_rfl) ++
        (I.ctors t c).ihTele ls ps ms := rfl

/-- **A wrapped minor is typed in `Γ` given inhabitants of the case telescope's binders**
(`wrapCase_minor_typed_subst` with the closing substitution built binder by binder,
`Metalean.SubstWF.append` on the three segments of `caseTele_split`): `xs₁` inhabit the ordinary
fields, `xs₂` the recursive fields, `xs₃` the induction hypotheses, each at its binder's type with
the earlier binders replaced by their inhabitants. -/
theorem wrapCase_minor_typed_inh {ι : Metalean.IndSig}
    (I : Metalean.Inductive ζ ι) (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase I η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A)
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (xs₂ : Fin (ι.ctors t c).nrecFields → Metalean.Expr ζ ℓ n)
    (xs₃ : Fin (ι.ctors t c).nrecFields → Metalean.Expr ζ ℓ n)
    (h₁ : ∀ j, E[Γ] ⊢ xs₁ j :
      (Metalean.Ctx.entry (p := n + j.val) ((I.ctors t c).ordinaryFieldTele η ls ps)
        (by omega) (by omega)).subst
        (Fin.append Metalean.Subst.id fun previous : Fin j.val =>
          xs₁ (previous.castLE j.isLt.le)))
    (h₂ : ∀ j, E[Γ] ⊢ xs₂ j :
      (Metalean.Ctx.entry (p := n + (ι.ctors t c).nfields + j.val)
        ((I.ctors t c).recursiveFieldTeleAux η ls (fun i => (ps i).wkN (ι.ctors t c).nfields)
          (Metalean.Expr.boundVars n (ι.ctors t c).nfields 0) (ι.ctors t c).nrecFields le_rfl)
        (by omega) (by omega)).subst
        (Fin.append (Fin.append Metalean.Subst.id xs₁) fun previous : Fin j.val =>
          xs₂ (previous.castLE j.isLt.le)))
    (h₃ : ∀ j, E[Γ] ⊢ xs₃ j :
      (Metalean.Ctx.entry (p := n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + j.val)
        ((I.ctors t c).ihTele ls ps ms) (by omega) (by omega)).subst
        (Fin.append (Fin.append (Fin.append Metalean.Subst.id xs₁) xs₂)
          fun previous : Fin j.val => xs₃ (previous.castLE j.isLt.le))) :
    ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  have hσ₁ := Metalean.SubstWF.append (Metalean.SubstWF.id hΓ) h₁
  have hσ₂ := Metalean.SubstWF.append hσ₁ h₂
  have hσ₃ := Metalean.SubstWF.append hσ₂ h₃
  rw [Tele.append_assoc, Tele.append_assoc] at hσ₃
  rw [show (I.ctors t c).ordinaryFieldTele η ls ps ++
      ((I.ctors t c).recursiveFieldTeleAux η ls (fun i => (ps i).wkN (ι.ctors t c).nfields)
        (Metalean.Expr.boundVars n (ι.ctors t c).nfields 0) (ι.ctors t c).nrecFields le_rfl ++
        (I.ctors t c).ihTele ls ps ms) = I.caseTele η ls ps ms t c by
    rw [caseTele_split, Tele.append_assoc]] at hσ₃
  refine wrapCase_minor_typed_subst I η ls ps ms t c metaOrder hΓ hw h _ hσ₃ fun v => ?_
  simp [Metalean.Ren.wkN, Fin.append_left, Metalean.Subst.id]

/-- **A wrapped minor is typed in `Γ` given values of the constructor's fields and of the induction
hypotheses** typed as in Metalean's constructor rule (`Defeq.ctorDF`) and ι-reduct
(`Ctor.ihTypeWith`): `xs₁` at the ordinary fields' types, `xs₂` at the recursive fields'
instantiated types, `xs₃` at the induction hypotheses' types over `xs₂`
(`wrapCase_minor_typed_inh`, with the binder types of `caseTele` rewritten as in Metalean's
typing of the ι-reduct, `ML Typing/Inductive.lean`). -/
theorem wrapCase_minor_typed_ctor {ι : Metalean.IndSig}
    (I : Metalean.Inductive ζ ι) (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase I η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A)
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (xs₂ : Fin (ι.ctors t c).nrecFields → Metalean.Expr ζ ℓ n)
    (xs₃ : Fin (ι.ctors t c).nrecFields → Metalean.Expr ζ ℓ n)
    (hfields : ∀ f, E[Γ] ⊢ xs₁ f :
      (((I.ctors t c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le)))
    (hrecFields : ∀ f, E[Γ] ⊢ xs₂ f :
      ((I.ctors t c).recursive f).instantiatedType η ls ps (Fin.append ps xs₁))
    (hihs : ∀ f, E[Γ] ⊢ xs₃ f : (I.ctors t c).ihTypeWith ls ms ps xs₁ xs₂ f) :
    ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  refine wrapCase_minor_typed_inh I η ls ps ms t c metaOrder hΓ hw h xs₁ xs₂ xs₃ ?_ ?_ ?_
  · intro j
    rw [Metalean.Ctor.ordinaryFieldTele]
    simpa [Metalean.Expr.boundVars] using hfields j
  · intro j
    rw [Metalean.Ctor.recursiveFieldTeleAux, Metalean.Ctx.entry_ofTypes,
      Metalean.Expr.wkN_subst_append]
    simpa [Metalean.Expr.boundVars] using hrecFields j
  · intro j
    rw [Metalean.Ctor.ihTele, Metalean.Ctx.entry_ofTypes, Metalean.Expr.wkN_subst_append,
      Metalean.Ctor.ihType]
    simpa [Metalean.Ctor.ihTypeWith, Metalean.CtorSig.fieldParams, Metalean.CtorSig.fieldOrdinary,
      Metalean.CtorSig.fieldRecursive] using hihs j

/-- A telescope from `n` to `n + 0` is empty. -/
theorem ctx_zero_nil {ℓ n : Nat} (Δ : Metalean.Ctx ζ ℓ n (n + 0)) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ' A =>
    have := tele_le Δ'
    simp only [Nat.add_eq, Nat.add_zero] at this
    omega

/-- **The value of a field-less constructor inhabits a recursive field of arity zero** in a block
without indices: a term of the inductive type at the parameters `ps` has the recursive field's
instantiated type (`RecField.instantiatedType`; arity `a = 0`, no indices). -/
theorem typed_instantiatedType_of_arity0 {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {ℓ n nf a : Nat} {tgt : Fin ι.nsorts} (fd : Metalean.RecField ζ ι nf a tgt) (ha : a = 0)
    (hni : ι.nindices tgt = 0) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (σ : Metalean.Subst ζ ℓ (ι.nparams + nf) n)
    {Γ : Metalean.Ctx ζ ℓ 0 n} {x : Metalean.Expr ζ ℓ n}
    (hx : E[Γ] ⊢ x : .ind η tgt ls ps (fun i => absurd i.isLt (by omega))) :
    E[Γ] ⊢ x : fd.instantiatedType η ls ps σ := by
  subst ha
  have he : fd.instantiatedType η ls ps σ = .ind η tgt ls ps (fd.instantiatedIndices ls σ) := by
    unfold Metalean.RecField.instantiatedType
    rw [ctx_zero_nil (fd.instantiatedTelescope ls σ)]
    rfl
  rw [he]
  have hi : fd.instantiatedIndices ls σ = fun i => absurd i.isLt (by omega) := by
    funext i
    exact absurd i.isLt (by omega)
  rw [hi]
  exact hx

/-- **The value of a field-less constructor is typed** at its inductive at the parameters `ps`, in a
block without indices (`Defeq.ctorDF` with no fields, the inductive's typing from the entry's
well-formedness, `EntryWF.ctorType`). -/
theorem ctor_nullary_typed (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hf : (ι.ctors s c).nfields = 0) (hr : (ι.ctors s c).nrecFields = 0)
    (hni : ι.nindices s = 0) :
    E[Γ] ⊢ .ctor η s c ls ps (fun f => absurd f.isLt (by omega))
        (fun f => absurd f.isLt (by omega)) :
      .ind η s ls ps (fun i => absurd i.isLt (by omega)) := by
  have h := Metalean.Defeq.ctorDF (η := η) (s := s) (c := c) (ls := ls) (ps₁ := ps) (ps₂ := ps)
    (fds₁ := fun f => absurd f.isLt (by omega)) (fds₂ := fun f => absurd f.isLt (by omega))
    (recFds₁ := fun f => absurd f.isLt (by omega)) (recFds₂ := fun f => absurd f.isLt (by omega))
    (fieldLevels := fun f => absurd f.isLt (by omega))
    (recFieldLevels := fun f => absurd f.isLt (by omega))
    hps (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
    (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
    ((hE.entryWF η).ctorType s c hps (fun f => absurd f.isLt (by omega)))
  have hi : ((E.get η).block.ctors s c).targetIndex ls ps (fun f => absurd f.isLt (by omega)) =
      fun i => absurd i.isLt (by omega) := by
    funext i
    exact absurd i.isLt (by omega)
  rwa [hi] at h

/-- An application to no arguments, at an arity that is zero. -/
theorem apps_of_eq_zero {ℓ n k : Nat} (hk : k = 0) (e : Metalean.Expr ζ ℓ n)
    (xs : Fin k → Metalean.Expr ζ ℓ n) : e.apps xs = e := by
  subst hk
  exact Metalean.Expr.apps_zero e xs

/-- **An inhabitant of an induction hypothesis of arity zero** in a block without indices: a term
of type `ms tgt r` (the motive applied to the recursive field's value) has the induction
hypothesis's type (`RecField.ihType`). -/
theorem typed_ihType_of_arity0 {ι : Metalean.IndSig} {ℓ n nf a : Nat} {tgt : Fin ι.nsorts}
    (fd : Metalean.RecField ζ ι nf a tgt) (ha : a = 0) (hni : ι.nindices tgt = 0)
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (σ : Metalean.Subst ζ ℓ (ι.nparams + nf) n) (r : Metalean.Expr ζ ℓ n)
    {Γ : Metalean.Ctx ζ ℓ 0 n} {y : Metalean.Expr ζ ℓ n} (hy : E[Γ] ⊢ y : .app (ms tgt) r) :
    E[Γ] ⊢ y : fd.ihType ls ms σ r := by
  subst ha
  have he : fd.ihType ls ms σ r = .app (ms tgt) r := by
    unfold Metalean.RecField.ihType Metalean.Inductive.motiveResult
    rw [ctx_zero_nil (fd.instantiatedTelescope ls σ), apps_of_eq_zero hni]
    rfl
  rw [he]
  exact hy

/-- **A wrapped minor is typed in its context, given field-less constructors**, for a block
without indices whose constructor `c` has recursive fields of arity zero (induction hypotheses
without arguments), when every sort `s` of the block has a constructor `c₀ s` without fields whose
minor `m₀ s` has the motive's type at that constructor's value (`hm₀`), and the ordinary fields of
`c` have inhabitants `xs₁` (`hfields`): the case telescope closes by `xs₁`, the values of the
field-less constructors at the recursive fields (`ctor_nullary_typed`,
`typed_instantiatedType_of_arity0`) and their minors at the induction hypotheses
(`typed_ihType_of_arity0`), through `wrapCase_minor_typed_ctor`. -/
theorem wrapCase_minor_typed_nullary (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase (E.get η).block η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (harity : ∀ f, (ι.ctors t c).recursiveArity f = 0) (hni : ∀ s, ι.nindices s = 0)
    (c₀ : (s : Fin ι.nsorts) → Fin (ι.nctors s))
    (hf₀ : ∀ s, (ι.ctors s (c₀ s)).nfields = 0) (hr₀ : ∀ s, (ι.ctors s (c₀ s)).nrecFields = 0)
    (m₀ : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (hm₀ : ∀ s, E[Γ] ⊢ m₀ s : .app (ms s) (.ctor η s (c₀ s) ls ps
      (fun f => absurd f.isLt (by have := hf₀ s; omega))
      (fun f => absurd f.isLt (by have := hr₀ s; omega))))
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (hfields : ∀ f, E[Γ] ⊢ xs₁ f :
      ((((E.get η).block.ctors t c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le))) :
    ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  refine wrapCase_minor_typed_ctor (E.get η).block η ls ps ms t c metaOrder hΓ hw h xs₁
    (fun f => .ctor η ((ι.ctors t c).recursiveTarget f) (c₀ _) ls ps
      (fun g => absurd g.isLt (by have := hf₀ ((ι.ctors t c).recursiveTarget f); omega))
      (fun g => absurd g.isLt (by have := hr₀ ((ι.ctors t c).recursiveTarget f); omega)))
    (fun f => m₀ ((ι.ctors t c).recursiveTarget f)) hfields (fun f => ?_) (fun f => ?_)
  · exact typed_instantiatedType_of_arity0 _ (harity f) (hni _) ls ps _
      (ctor_nullary_typed hE η _ (c₀ _) ls ps hps (hf₀ _) (hr₀ _) (hni _))
  · unfold Metalean.Ctor.ihTypeWith
    exact typed_ihType_of_arity0 _ (harity f) (hni _) ls ms _ _ (hm₀ _)

/-- **The recursor at the value of a field-less constructor has the motive's type there**, in a
block without indices (`Defeq.recrDF` with the field-less constructor's value as the major,
`ctor_nullary_typed`): an inhabitant of `ms s (c₀ ps)` built from the recursor node's parameters,
motives and minors, with no unfolding of the minor's type. -/
theorem recr_nullary_typed (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (s : Fin ι.nsorts) (c₀ : Fin (ι.nctors s)) {ls : Fin ι.nlevels → Metalean.Level ℓ}
    {l : Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s₁, E[Γ] ⊢ ms s₁ : (E.get η).block.motiveType η ls ps l s₁)
    (hmins : ∀ s₁ c₁, E[Γ] ⊢ mins s₁ c₁ : (E.get η).block.caseFnType η ls ps ms s₁ c₁)
    (hf₀ : (ι.ctors s c₀).nfields = 0) (hr₀ : (ι.ctors s c₀).nrecFields = 0)
    (hni : ι.nindices s = 0) :
    E[Γ] ⊢ .recr η s ls l ps ms mins (fun i => absurd i.isLt (by omega))
        (.ctor η s c₀ ls ps (fun f => absurd f.isLt (by omega))
          (fun f => absurd f.isLt (by omega))) :
      .app (ms s) (.ctor η s c₀ ls ps (fun f => absurd f.isLt (by omega))
        (fun f => absurd f.isLt (by omega))) := by
  have hmaj := ctor_nullary_typed hE η s c₀ ls ps hps hf₀ hr₀ hni
  have his : ∀ i : Fin (ι.nindices s), E[Γ] ⊢ (fun i : Fin (ι.nindices s) =>
      (absurd i.isLt (by omega) : Metalean.Expr ζ ℓ n)) i :
      (E.get η).block.indexType ls s ps (fun i => absurd i.isLt (by omega)) i :=
    fun i => absurd i.isLt (by omega)
  have h := Metalean.Defeq.recrDF hrec hps hms hmins his hmaj
    ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hmaj)
  unfold Metalean.Inductive.motiveResult at h
  rwa [apps_of_eq_zero hni] at h

/-- **A wrapped minor is typed, from the recursor node's typing**: in a typed recursor node of a block without indices, the minor that Metalean's
front end wraps for a constructor `c` whose recursive fields have arity zero is typed in `Γ`, when
every sort of the block has a constructor without fields (`c₀`) and the ordinary fields of `c` have
inhabitants (`hfields`). The induction hypotheses are closed by the recursor itself at the
field-less constructors' values (`recr_nullary_typed`), the recursive fields by those values. -/
theorem wrapCase_minor_typed_recr (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n}
    (hR : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T)
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (metaOrder : List Nat) {minor : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase (E.get η).block η ls ps ms t c metaOrder minor =
      .ok (mins t c))
    (harity : ∀ f, (ι.ctors t c).recursiveArity f = 0) (hni : ∀ s₁, ι.nindices s₁ = 0)
    (c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (hf₀ : ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nfields = 0) (hr₀ : ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nrecFields = 0)
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (hfields : ∀ f, E[Γ] ⊢ xs₁ f :
      ((((E.get η).block.ctors t c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le))) :
    ∃ T' : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T' := by
  obtain ⟨hrec, hps, hms, hmins, -, -⟩ := Metalean.Defeq.recr_typed hE hR
  exact wrapCase_minor_typed_nullary hE η ls ps ms t c metaOrder hΓ hw (hmins t c) hps harity hni
    c₀ hf₀ hr₀ _ (fun s₁ => recr_nullary_typed hE η hΓ s₁ (c₀ s₁) hrec hps hms hmins (hf₀ s₁)
      (hr₀ s₁) (hni s₁)) xs₁ hfields

end Middle.Feat.BrecOn
