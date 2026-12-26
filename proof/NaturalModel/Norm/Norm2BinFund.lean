import NaturalModel.Norm.Norm2BinTy
import NaturalModel.Norm.Norm2Ctor
import NaturalModel.Norm.Norm1BinFund

/-!
# The fundamental lemma of the binary relation with inductive types

The fundamental lemma of `Norm1BinFund.lean` for `TyB2` over environments whose signatures
have definitions, opaque constants and inductive blocks (`NFASigs`, a consequence of
`NFAEnv`): `fundB2`, by induction on Metalean's `Defeq`, for derivations in a prefix of the
environment mapped into it. The rules of the core (variables, sorts, constants with δ and
opaque constants, application, λ, Π, conversion, β, ζ, η, proof irrelevance) are proved as
there, over weak-head reduction with recursors; the quotient rules are vacuous (no quotient in
`NFASigs`). ι is proved as β is, by weak-head expansion from the right-hand side
(`iota_red_map`); η for structures by `etaStruct_valid` (from `eta_rel`, `Norm2Eta.lean`);
constructors by `ctorDF_valid` (from `ctor_rel`, `Norm2Ctor.lean`; the recursive fields of the
blocks of `NFASigs` have arity `0`); recursors with a motive into `Prop` by `recrDF_prop_valid`
(the result is a proposition, related by `≡`); the inductive types of propositions and of
blocks without ordinary fields by `indDF_simple_valid`, of blocks whose ordinary fields are
parameters by `indDF_param_valid`. The fields of `IndRecrValid E` are the rest of `recrDF` (motive
not into `Prop`, at blocks of level other than `0`, and the large eliminations of propositions,
`recrDFProp`), which say that the rule preserves validity (`ValidP`: both sides related at every
pair of related substitutions). `IndRulesValid E` adds the relation of the field types of the other
blocks (`fieldTyRel`; from it `indDF` is `indDF_fieldTyRel_valid_all`, `Norm3IndDF.lean`), which
`indRulesValid_of_recr` (`Norm3IndDFRec.lean`) proves from `IndRecrValid E`. The induction itself is in `Norm2Fund.lean`, after the
recursors at sorts without fields (`Norm2Nullary.lean`).
-/

namespace NaturalModel.Norm

open Metalean Relation CategoryTheory

variable {ζ₀ ζ : Sigs}

/-! ## Signatures of NF-A -/

/-- Signatures of definitions, opaque constants and inductive blocks. -/
inductive NFASigs : Sigs → Prop
  | nil : NFASigs .nil
  | def {ζ : Sigs} {ℓ : Nat} : NFASigs ζ → NFASigs (ζ.snoc (.const .def ℓ))
  | opaque {ζ : Sigs} {ℓ : Nat} : NFASigs ζ → NFASigs (ζ.snoc (.const .opaque ℓ))
  | ind {ζ : Sigs} {ι : IndSig} : NFASigs ζ → (∀ s c f, (ι.ctors s c).recursiveArity f = 0) →
      NFASigs (ζ.snoc (.inductive ι))

theorem NFAEnv.sigs {E : Env ζ} (h : NFAEnv E) : NFASigs ζ := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | «opaque» _ ih => exact .opaque ih
  | enum _ hEn _ ih => exact .ind ih fun s c f => (Fin.cast (hEn.noRec s c) f).elim0
  | fblock _ hF _ _ ih => exact .ind ih hF.arity0
  | gblock _ hG _ _ ih => exact .ind ih hG.arity0
  | pblock _ hP _ ih => exact .ind ih fun s c f => (Fin.cast (hP.noRec s c) f).elim0
  | iblock _ hI _ _ _ ih => exact .ind ih hI.arity0

/-- The recursive fields of the blocks of `NFASigs` signatures have arity `0`. -/
theorem NFASigs.arity0 (h : NFASigs ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    (ι.ctors s c).recursiveArity f = 0 := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η
  | ind _ har ih =>
    cases η with
    | here => exact har s c f
    | there η => exact ih η

theorem NFASigs.not_quot (h : NFASigs ζ) (η : Head ζ .quot) : False := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η
  | ind _ _ ih => cases η with | there η => exact ih η

theorem NFASigs.not_axiom (h : NFASigs ζ) {k : Nat} (η : Head ζ (.const .axiom k)) : False := by
  induction h with
  | nil => cases η
  | «def» _ ih => cases η with | there η => exact ih η
  | «opaque» _ ih => cases η with | there η => exact ih η
  | ind _ _ ih => cases η with | there η => exact ih η

/-! ## Symmetry, transitivity and inversions of `TyB2` -/

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

theorem TyB2.symm {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t t' : Expr ζ 0 n} (ht : P t t') : P t' t :=
  (TyB2.per hE h hΓ).1 _ _ ht

theorem TyB2.trans {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t t' t'' : Expr ζ 0 n} (ht : P t t') (ht' : P t' t'') : P t t'' :=
  (TyB2.per hE h hΓ).2 _ _ _ ht ht'

/-- The elements of a reducible proposition: all proofs are related. -/
theorem TyB2.prop_inv {K n : Nat} {Γ : Ctx ζ 0 0 n} {X : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ X P) (hΓ : E[Γ] ⊢ ok)
    (hX : E[Γ] ⊢ X : .prop) : ∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : X := by
  have h0 : TyB2 E K Γ X fun t t' => E[Γ] ⊢ t ≡ t' : X := by
    rw [TyB2_eq]; exact .prop hX fun _ _ => Iff.rfl
  exact TyB2.det hE h h0 hΓ

/-- The elements of a reducible sort are the related types of its level. -/
theorem TyB2.sort_inv {K n : Nat} {Γ : Ctx ζ 0 0 n} {l : Level 0}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ (.sort l) P) (hΓ : E[Γ] ⊢ ok) :
    ∀ A A', P A A' ↔ E[Γ] ⊢ A ≡ A' : .sort l ∧ UnivB2 E l Γ A A' ∧ NeCompat2 E Γ A A' := by
  rw [TyB2_eq] at h
  cases h with
  | prop hT _ =>
    exact absurd (sort_uniq hE hΓ .sortDF hT) (Level.succ_ne_zero l)
  | ne _ _ hT he _ =>
    have := WhNfX.det (.sort l) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT hP =>
    have := WhNfX.det (.sort l) (.sort l') .refl hT
    cases this
    exact hP
  | pi PA PB _ _ hT _ _ _ _ _ _ =>
    have := WhNfX.det (.sort l) (.forallE _ _) .refl hT
    cases this
  | ind PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.sort l) (.ind _ _ _ _ _) .refl hT
    cases this
  | struct _ PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.sort l) (.ind _ _ _ _ _) .refl hT
    cases this

end

/-! ## Related elements of related types -/

/-- `e` and `e'` are related elements of `T` and `T'`, which have one element relation. -/
def VOut2 (E : Env ζ) {m : Nat} (Δ : Ctx ζ 0 0 m) (T T' e e' : Expr ζ 0 m) : Prop :=
  ∃ K P, TyB2 E K Δ T P ∧ TyB2 E K Δ T' P ∧ P e e'

section
variable {E : Env ζ} (hE : EnvWF E)
include hE
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

theorem VOut2.symm (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e') :
    VOut2 E Δ T' T e' e := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h2, h1, TyB2.symm hE h1 hΔ h3⟩

theorem VOut2.trans (hΔ : E[Δ] ⊢ ok) {T T' T'' e e' e'' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e')
    (h' : VOut2 E Δ T' T'' e' e'') : VOut2 E Δ T T'' e e'' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  obtain ⟨K', Q, g1, g2, g3⟩ := h'
  have := TyB2.det_eq hE g1 h2 hΔ
  subst this
  exact ⟨max K K', Q, TyB2.cumul (le_max_left _ _) h1, TyB2.cumul (le_max_right _ _) g2,
    TyB2.trans hE h1 hΔ h3 g3⟩

/-- From `e₁ ~ e₂` and `e₁' ~ e₂` (at the right type) follows `e₁ ~ e₁'`. -/
theorem VOut2.left_refl (hΔ : E[Δ] ⊢ ok) {T T' e₁ e₂ e₁' : Expr ζ 0 m} (h : VOut2 E Δ T T' e₁ e₂)
    (h' : VOut2 E Δ T' T' e₁' e₂) : VOut2 E Δ T T' e₁ e₁' :=
  VOut2.trans hE hΔ h (VOut2.symm hE hΔ h')

omit hE in
theorem UnivB2.at_id {l : Level 0} {A A' : Expr ζ 0 m} (h : UnivB2 E l Δ A A')
    (hΔ : E[Δ] ⊢ ok) : ∃ P, TyB2 E (lev l) Δ A P ∧ TyB2 E (lev l) Δ A' P := by
  have := h Δ Ren.id (TRen.id hΔ)
  simpa using this

theorem VOut2.sort_inv (hΔ : E[Δ] ⊢ ok) {l : Level 0} {A A' : Expr ζ 0 m}
    (h : VOut2 E Δ (.sort l) (.sort l) A A') :
    E[Δ] ⊢ A ≡ A' : .sort l ∧ UnivB2 E l Δ A A' ∧ NeCompat2 E Δ A A' := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  exact (TyB2.sort_inv hE h1 hΔ A A').1 h3

/-- Related elements of a type that is related to another in a universe. -/
theorem VOut2.of_univ (hΔ : E[Δ] ⊢ ok) {l : Level 0} {T T' e e' : Expr ζ 0 m}
    (hU : UnivB2 E l Δ T T') {K : Nat} {P : Expr ζ 0 m → Expr ζ 0 m → Prop} (h : TyB2 E K Δ T P)
    (he : P e e') : VOut2 E Δ T T' e e' := by
  obtain ⟨Q, h1, h2⟩ := hU.at_id hΔ
  have := TyB2.det_eq hE h h1 hΔ
  subst this
  exact ⟨_, P, h1, h2, he⟩

theorem VOut2.mono (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} {l : Level 0}
    (hU : UnivB2 E l Δ T T') (h : VOut2 E Δ T T' e e') {k : Nat} {Θ : Ctx ζ 0 0 k} {ρ : Ren m k}
    (hρ : TRen E Θ Δ ρ) : VOut2 E Θ (ren ρ T) (ren ρ T') (ren ρ e) (ren ρ e') := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  obtain ⟨P', g1, g2⟩ := TyB2.mono hE h1 hΔ hρ
  exact VOut2.of_univ hE hρ.wf (hU.mono hρ) g1 (g2 _ _ h3)

theorem VOut2.refl_left (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e') :
    VOut2 E Δ T T' e e := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB2.trans hE h1 hΔ h3 (TyB2.symm hE h1 hΔ h3)⟩

theorem VOut2.refl_right (hΔ : E[Δ] ⊢ ok) {T T' e e' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e') :
    VOut2 E Δ T T' e' e' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB2.trans hE h1 hΔ (TyB2.symm hE h1 hΔ h3) h3⟩

/-- Weak-head expansion of related elements on the left. -/
theorem VOut2.head_left (hΔ : E[Δ] ⊢ ok) {T T' t s s' : Expr ζ 0 m} (h : VOut2 E Δ T T' s s')
    (hred : E ⊢ t ⤳ₓ* s) (ht : E[Δ] ⊢ t : T) : VOut2 E Δ T T' t s' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  exact ⟨K, P, h1, h2, TyB2.head hE h1 hΔ hred ht h3⟩

/-- Weak-head expansion of related elements on both sides. -/
theorem VOut2.head2 (hΔ : E[Δ] ⊢ ok) {T T' t t' s s' : Expr ζ 0 m} (h : VOut2 E Δ T T' s s')
    (hred : E ⊢ t ⤳ₓ* s) (ht : E[Δ] ⊢ t : T) (hred' : E ⊢ t' ⤳ₓ* s') (ht' : E[Δ] ⊢ t' : T') :
    VOut2 E Δ T T' t t' := by
  obtain ⟨K, P, h1, h2, h3⟩ := h
  have g1 := TyB2.head hE h1 hΔ hred ht h3
  have g2 := TyB2.head hE h2 hΔ hred' ht' (TyB2.symm hE h1 hΔ g1)
  exact ⟨K, P, h1, h2, TyB2.symm hE h1 hΔ g2⟩

end

/-! ## Related substitutions -/

/-- Related substitutions: every variable goes to related elements of related types. -/
def SemSubEq2 (E : Env ζ) {n m : Nat} (Δ : Ctx ζ 0 0 m) (Γ : Ctx ζ 0 0 n)
    (σ σ' : Subst ζ 0 n m) : Prop :=
  E[Δ] ⊢ ok ∧ ∀ v, ∃ l, E[Δ] ⊢ (Γ.get v).subst σ ≡ (Γ.get v).subst σ' : .sort l ∧
    UnivB2 E l Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') ∧
    VOut2 E Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') (σ v) (σ' v)

section
variable {E : Env ζ} (hE : EnvWF E)
include hE
variable {n m : Nat} {Δ : Ctx ζ 0 0 m} {Γ : Ctx ζ 0 0 n} {σ σ' : Subst ζ 0 n m}

omit hE in
theorem SemSubEq2.substWF (h : SemSubEq2 E Δ Γ σ σ') : E[Δ] ⊢ σ ⊣ Γ := fun v => by
  obtain ⟨_, _, _, K, P, h1, _, h3⟩ := h.2 v
  exact (TyB2U.typed (by rw [TyB2_eq] at h1; exact h1) h3).left

omit hE in
theorem SemSubEq2.substWF' (h : SemSubEq2 E Δ Γ σ σ') : E[Δ] ⊢ σ' ⊣ Γ := fun v => by
  obtain ⟨_, _, _, K, P, _, h2, h3⟩ := h.2 v
  exact (TyB2U.typed (by rw [TyB2_eq] at h2; exact h2) h3).right

theorem SemSubEq2.symm (h : SemSubEq2 E Δ Γ σ σ') : SemSubEq2 E Δ Γ σ' σ := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  exact ⟨l, d.symm, u.symm, o.symm hE h.1⟩

theorem SemSubEq2.trans {σ'' : Subst ζ 0 n m} (h : SemSubEq2 E Δ Γ σ σ')
    (h' : SemSubEq2 E Δ Γ σ' σ'') : SemSubEq2 E Δ Γ σ σ'' := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  obtain ⟨l', d', u', o'⟩ := h'.2 v
  have hl := sort_uniq hE h.1 d.right d'.left
  subst hl
  exact ⟨l, d.trans d', u.trans hE u', o.trans hE h.1 o'⟩

theorem SemSubEq2.refl' (h : SemSubEq2 E Δ Γ σ σ') : SemSubEq2 E Δ Γ σ' σ' :=
  (h.symm hE).trans hE h

theorem SemSubEq2.refl (h : SemSubEq2 E Δ Γ σ σ') : SemSubEq2 E Δ Γ σ σ :=
  h.trans hE (h.symm hE)

theorem SemSubEq2.mono (h : SemSubEq2 E Δ Γ σ σ') {k : Nat} {Θ : Ctx ζ 0 0 k} {ρ : Ren m k}
    (hρ : TRen E Θ Δ ρ) : SemSubEq2 E Θ Γ (σ.comp (renS ρ)) (σ'.comp (renS ρ)) := by
  refine ⟨hρ.wf, fun v => ?_⟩
  obtain ⟨l, d, u, o⟩ := h.2 v
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [← ren_subst, ← ren_subst]; exact hρ.defeq d
  · rw [← ren_subst, ← ren_subst]; exact u.mono hρ
  · rw [← ren_subst, ← ren_subst]; exact VOut2.mono hE h.1 u o hρ

omit hE in
theorem SemSubEq2.extend (h : SemSubEq2 E Δ Γ σ σ') {A : Expr ζ 0 n} {l : Level 0}
    (hA : E[Δ] ⊢ A.subst σ ≡ A.subst σ' : .sort l) (hU : UnivB2 E l Δ (A.subst σ) (A.subst σ'))
    {a a' : Expr ζ 0 m} (ha : VOut2 E Δ (A.subst σ) (A.subst σ') a a') :
    SemSubEq2 E Δ (Γ.snoc A) (σ.extend a) (σ'.extend a') := by
  refine ⟨h.1, fun v => ?_⟩
  cases v using Fin.lastCases with
  | last =>
    refine ⟨l, ?_, ?_, ?_⟩ <;> simpa [Expr.wk_subst_extend]
  | cast v =>
    rw [Γ.get_snoc A v.castSucc (Nat.ne_of_lt v.isLt), Subst.extend_castSucc,
      Subst.extend_castSucc]
    simpa [Expr.wk_subst_extend] using h.2 v

/-- Lifting related substitutions under a binder. -/
theorem SemSubEq2.lift (h : SemSubEq2 E Δ Γ σ σ') {A : Expr ζ 0 n} {l : Level 0}
    (hA : E[Δ] ⊢ A.subst σ ≡ A.subst σ' : .sort l) (hU : UnivB2 E l Δ (A.subst σ) (A.subst σ')) :
    SemSubEq2 E (Δ.snoc (A.subst σ)) (Γ.snoc A) σ.lift σ'.lift := by
  have hok : E[Δ.snoc (A.subst σ)] ⊢ ok := h.1.snoc ⟨_, hA.left⟩
  have hw := TRen.wk (E := E) hok
  have hs := h.mono hE hw
  rw [subst_lift_eq σ, subst_lift_eq σ']
  have e1 : A.subst (σ.comp (renS (Ren.wkFrom m))) = (A.subst σ).wk := by
    rw [← ren_subst, ren_wkFrom]
  have e2 : A.subst (σ'.comp (renS (Ren.wkFrom m))) = (A.subst σ').wk := by
    rw [← ren_subst, ren_wkFrom]
  have hU' := hU.mono hw
  rw [ren_wkFrom, ren_wkFrom] at hU'
  have hA' := hw.defeq hA
  rw [ren_wkFrom, ren_wkFrom] at hA'
  simp only [ren_sort] at hA'
  refine hs.extend (l := l) (by rw [e1, e2]; exact hA') (by rw [e1, e2]; exact hU') ?_
  rw [e1, e2]
  obtain ⟨P, h1, h2⟩ := hU'.at_id hok
  have hx : E[Δ.snoc (A.subst σ)] ⊢ .var (Fin.last m) : (A.subst σ).wk := by
    have := hok.var (Fin.last m)
    rwa [Ctx.get_last] at this
  exact ⟨_, P, h1, h2, TyB2.reflect hE h1 hok hx ⟨_, _, .refl, .refl, .var _⟩⟩

omit hE in
theorem SemSubEq2.var_out (h : SemSubEq2 E Δ Γ σ σ') (v : Var n) :
    VOut2 E Δ ((Γ.get v).subst σ) ((Γ.get v).subst σ') (σ v) (σ' v) := by
  obtain ⟨_, _, _, o⟩ := h.2 v
  exact o

end

/-! ## Universes, Π-types and application -/

section
variable {E : Env ζ} (hE : EnvWF E)
include hE
variable {m : Nat} {Δ : Ctx ζ 0 0 m}

omit hE in
/-- A sort is reducible above its level. -/
theorem tyB2_sort (l : Level 0) {K : Nat} (hK : lev l < K) :
    TyB2 E K Δ (.sort l) fun A A' => E[Δ] ⊢ A ≡ A' : .sort l ∧ UnivB2 E l Δ A A' ∧
      NeCompat2 E Δ A A' := by
  rw [TyB2_eq]; exact .univ l hK .sortDF .refl fun _ _ => Iff.rfl

omit hE in
theorem univB2_sort (l : Level 0) : UnivB2 E (.succ l) Δ (.sort l) (.sort l) := by
  intro k Θ ρ _
  exact ⟨_, tyB2_sort l (by rw [lev_succ]; omega), tyB2_sort l (by rw [lev_succ]; omega)⟩

omit hE in
theorem neCompat2_whnf {A A' : Expr ζ 0 m} (hA : WhnfX E A) (hA' : WhnfX E A') (hn : ¬ IsNeX E A)
    (hn' : ¬ IsNeX E A') : NeCompat2 E Δ A A' :=
  ⟨A, A', .refl, hA, .refl, hA', fun h => (h.elim hn hn').elim⟩

omit hE in
theorem TyB2.congr {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hPQ : ∀ t t', P t t' ↔ Q t t') :
    TyB2 E K Γ T Q := by
  have : P = Q := funext fun t => funext fun t' => propext (hPQ t t')
  subst this; exact h

/-- Two Π-types with related domains and related codomains are reducible with one relation. -/
theorem pi_pair2 {A A₂ : Expr ζ 0 m} {B B₂ : Expr ζ 0 (m + 1)}
    {l₁ l₂ : Level 0} (hAA : E[Δ] ⊢ A ≡ A₂ : .sort l₁) (hUA : UnivB2 E l₁ Δ A A₂)
    (hBB : E[Δ.snoc A] ⊢ B ≡ B₂ : .sort l₂)
    (hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ →
      VOut2 E Θ (ren ρ A) (ren ρ A₂) a a' →
        E[Θ] ⊢ cod B ρ a ≡ cod B₂ ρ a' : .sort l₂ ∧ UnivB2 E l₂ Θ (cod B ρ a) (cod B₂ ρ a')) :
    ∃ P, TyB2 E (lev (.imax l₁ l₂)) Δ (.forallE A B) P ∧
      TyB2 E (lev (.imax l₁ l₂)) Δ (.forallE A₂ B₂) P ∧
      ∀ f f', P f f' ↔ E[Δ] ⊢ f ≡ f' : .forallE A B ∧ (l₂ ≠ .zero → ∀ {k : Nat}
        (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ →
          VOut2 E Θ (ren ρ A) (ren ρ A₂) a a' →
            VOut2 E Θ (cod B ρ a) (cod B₂ ρ a') (.app (ren ρ f) a) (.app (ren ρ f') a')) := by
  have hB₂ : E[Δ.snoc A₂] ⊢ B ≡ B₂ : .sort l₂ := Defeq.snocConv hAA hBB
  have hpi : E[Δ] ⊢ .forallE A B ≡ .forallE A₂ B₂ : .sort (.imax l₁ l₂) :=
    .forallEDF hAA hBB hB₂
  have hTT : E[Δ] ⊢ .forallE A B ≡ .forallE A₂ B₂ typ := .ofDefEq hpi
  by_cases hl : l₂ = .zero
  · subst hl
    rw [level_imax_zero] at hpi
    refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : .forallE A B, ?_, ?_, fun f f' => ?_⟩
    · rw [TyB2_eq]; exact .prop hpi.left fun _ _ => Iff.rfl
    · rw [TyB2_eq]; exact .prop hpi.right fun _ _ => ⟨hTT.conv, hTT.symm.conv⟩
    · exact ⟨fun h => ⟨h, fun h => (h rfl).elim⟩, fun h => h.1⟩
  -- the relations of the domain and of the codomain
  let PA : KRel ζ m := fun Θ ρ a a' => VOut2 E Θ (ren ρ A) (ren ρ A₂) a a'
  let PB : KRel2 ζ m := fun Θ ρ a t t' => ∃ K R, TyB2 E K Θ (cod B ρ a) R ∧ R t t'
  have hle := lev_imax_ge (l₁ := l₁) hl
  -- the domain at every renaming
  have hdomB : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k), TRen E Θ Δ ρ →
      TyB2 E (lev l₁) Θ (ren ρ A) (PA Θ ρ) ∧ TyB2 E (lev l₁) Θ (ren ρ A₂) (PA Θ ρ) := by
    intro k Θ ρ hρ
    obtain ⟨R, h1, h2⟩ := hUA Θ ρ hρ
    have hR : ∀ a a', R a a' ↔ PA Θ ρ a a' := fun a a' =>
      ⟨fun h => ⟨_, R, h1, h2, h⟩, fun ⟨K, Q, g1, _, g3⟩ =>
        (TyB2.det hE g1 h1 hρ.wf a a').1 g3⟩
    exact ⟨h1.congr hR, h2.congr hR⟩
  have hPA_refl : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' → PA Θ ρ a a ∧ PA Θ ρ a' a' := by
    intro k Θ ρ a a' hρ ha
    exact ⟨VOut2.refl_left hE hρ.wf ha, VOut2.refl_right hE hρ.wf ha⟩
  -- the codomain of `B` at related arguments has one relation, which is that of `B₂`
  have hcodB : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' →
        TyB2 E (lev l₂) Θ (cod B ρ a) (PB Θ ρ a) ∧ TyB2 E (lev l₂) Θ (cod B₂ ρ a') (PB Θ ρ a) := by
    intro k Θ ρ a a' hρ ha
    obtain ⟨R, h1, h2⟩ := (hcod Θ ρ a a' hρ ha).2.at_id hρ.wf
    have hR : ∀ t t', R t t' ↔ PB Θ ρ a t t' := fun t t' =>
      ⟨fun h => ⟨_, R, h1, h⟩, fun ⟨K, Q, g1, g2⟩ => (TyB2.det hE g1 h1 hρ.wf t t').1 g2⟩
    exact ⟨h1.congr hR, h2.congr hR⟩
  have hresp : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
      TRen E Θ Δ ρ → PA Θ ρ a a' → ∀ t t', PB Θ ρ a t t' ↔ PB Θ ρ a' t t' := by
    intro k Θ ρ a a' hρ ha t t'
    have g1 := hcodB Θ ρ a a' hρ ha
    have g2 := hcodB Θ ρ a' a' hρ (hPA_refl Θ ρ a a' hρ ha).2
    exact TyB2.det hE g1.2 g2.2 hρ.wf t t'
  refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : .forallE A B ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k)
      (ρ : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ → PA Θ ρ a a' →
        PB Θ ρ a (.app (ren ρ f) a) (.app (ren ρ f') a'), ?_, ?_, fun f f' => ?_⟩
  · rw [TyB2_eq]
    refine .pi PA PB hl hpi.left .refl hAA.left hBB.left (fun Θ ρ hρ => ?_)
      (fun Θ ρ a a' hρ ha => ?_) hresp fun _ _ => Iff.rfl
    · have := TyB2.cumul hle.1 (hdomB Θ ρ hρ).1; rwa [TyB2_eq] at this
    · have := TyB2.cumul hle.2 (hcodB Θ ρ a a' hρ ha).1; rwa [TyB2_eq] at this
  · rw [TyB2_eq]
    refine .pi PA PB hl hpi.right .refl hAA.right hB₂.right (fun Θ ρ hρ => ?_)
      (fun Θ ρ a a' hρ ha => ?_) hresp fun _ _ => and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl
    · have := TyB2.cumul hle.1 (hdomB Θ ρ hρ).2; rwa [TyB2_eq] at this
    · have := TyB2.cumul hle.2 (hcodB Θ ρ a a hρ (hPA_refl Θ ρ a a' hρ ha).1).2
      rwa [TyB2_eq] at this
  · refine and_congr Iff.rfl ⟨fun H _ => fun Θ ρ a a' hρ ha => ?_, fun H _ Θ ρ a a' hρ ha => ?_⟩
    · obtain ⟨K, R, g1, g2⟩ := H Θ ρ a a' hρ ha
      exact VOut2.of_univ hE hρ.wf (hcod Θ ρ a a' hρ ha).2 g1 g2
    · obtain ⟨K, R, g1, _, g3⟩ := H hl Θ ρ a a' hρ ha
      exact ⟨K, R, g1, g3⟩

/-- Application of related functions to related arguments. -/
theorem TyB2.app_rel (hΔ : E[Δ] ⊢ ok) {K K' K'' : Nat} {A f f' a a' : Expr ζ 0 m}
    {B : Expr ζ 0 (m + 1)} {P Q R : Expr ζ 0 m → Expr ζ 0 m → Prop}
    (h : TyB2 E K Δ (.forallE A B) P) (hf : P f f') (hA : TyB2 E K' Δ A Q) (ha : Q a a')
    (hB : TyB2 E K'' Δ (B.inst a) R) : R (.app f a) (.app f' a') := by
  have haa : E[Δ] ⊢ a ≡ a' : A := TyB2U.typed (by rw [TyB2_eq] at hA; exact hA) ha
  rw [TyB2_eq] at h
  cases h with
  | prop hT hP =>
    obtain ⟨_, hu⟩ := (hP f f').1 hf |>.regular
    obtain ⟨l₁, l₂, hA1, hB2, _⟩ := Defeq.forallE_ty_inv hT
    have hs := sort_uniq hE hΔ (.forallEDF hA1 hB2 hB2) hT
    have h2 := level_imax_eq_zero hs
    subst h2
    have hBa : E[Δ] ⊢ B.inst a : .prop := hB2.substitution (SubstWF.inst hΔ haa.left)
    rw [TyB2.prop_inv hE hB hΔ hBa]
    exact app_congr ((hP f f').1 hf) haa
  | ne _ _ hT he _ =>
    have := WhNfX.det (.forallE _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT _ =>
    have := WhNfX.det (.forallE _ _) (.sort l') .refl hT
    cases this
  | ind PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | struct _ PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | pi PA PB hl hT hTp hA' hB' hdom hcod hresp hP =>
    have := WhNfX.det (.forallE _ _) (.forallE _ _) .refl hTp
    simp only [Expr.forallE.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hdA : TyB2 E K Δ A (PA Δ Ren.id) := by
      have := hdom Δ Ren.id (TRen.id hΔ); rw [ren_id_eq] at this; rw [TyB2_eq]; exact this
    have ha' : PA Δ Ren.id a a' := (TyB2.det hE hA hdA hΔ a a').1 ha
    have hc : TyB2 E K Δ (B.inst a) (PB Δ Ren.id a) := by
      have := hcod Δ Ren.id a a' (TRen.id hΔ) ha'; rw [cod_id] at this; rw [TyB2_eq]; exact this
    have r := ((hP f f').1 hf).2 Δ Ren.id a a' (TRen.id hΔ) ha'
    rw [ren_id_eq, ren_id_eq] at r
    exact (TyB2.det hE hc hB hΔ _ _).1 r

/-- Extensionality: a function whose applications reduce to those of a related function is
related. -/
theorem TyB2.ext {K : Nat} {A L f f' : Expr ζ 0 m} {B : Expr ζ 0 (m + 1)}
    {P : Expr ζ 0 m → Expr ζ 0 m → Prop} (h : TyB2 E K Δ (.forallE A B) P)
    (hL : E[Δ] ⊢ L ≡ f : .forallE A B)
    (hred : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a : Expr ζ 0 k), TRen E Θ Δ ρ →
      E ⊢ .app (ren ρ L) a ⤳ₓ* .app (ren ρ f) a) (hf : P f f') : P L f' := by
  rw [TyB2_eq] at h
  cases h with
  | prop hT hP => rw [hP] at hf ⊢; exact hL.trans hf
  | ne _ _ hT he _ =>
    have := WhNfX.det (.forallE _ _) (.ne he) .refl hT
    subst this; cases he
  | univ l' hl' _ hT _ =>
    have := WhNfX.det (.forallE _ _) (.sort l') .refl hT
    cases this
  | ind PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | struct _ PF _ _ _ hT _ _ _ =>
    have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) .refl hT
    cases this
  | pi PA PB hl hT hTp hA' hB' hdom hcod hresp hP =>
    have := WhNfX.det (.forallE _ _) (.forallE _ _) .refl hTp
    simp only [Expr.forallE.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [hP] at hf ⊢
    refine ⟨hL.trans hf.1, fun Θ ρ a a' hρ ha => ?_⟩
    have hc := hcod Θ ρ a a' hρ ha
    have haA : E[Θ] ⊢ a : ren ρ A := ((hdom Θ ρ hρ).typed ha).left
    have hLρ : E[Θ] ⊢ ren ρ L : .forallE (ren ρ A) (B.subst (renS ρ).lift) := hρ.defeq hL.left
    exact TyB2U.head hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
      (fun _ _ _ _ _ _ _ h hred ht => UnivB2.head hE h hred ht)
      (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' => h.trans hE h') hc hρ.wf (hred Θ ρ a hρ)
      (app_congr hLρ haA) (hf.2 Θ ρ a a' hρ ha)

end

/-! ## Reduction and typing helpers -/

section
variable {E : Env ζ} {m : Nat} {Δ : Ctx ζ 0 0 m}

theorem VOut2.typed_left {T T' e e' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e') :
    E[Δ] ⊢ e ≡ e' : T := by
  obtain ⟨K, P, h1, _, h3⟩ := h
  exact TyB2U.typed (by rw [TyB2_eq] at h1; exact h1) h3

theorem VOut2.typed_right {T T' e e' : Expr ζ 0 m} (h : VOut2 E Δ T T' e e') :
    E[Δ] ⊢ e ≡ e' : T' := by
  obtain ⟨K, P, _, h2, h3⟩ := h
  exact TyB2U.typed (by rw [TyB2_eq] at h2; exact h2) h3

end

/-! ## The fundamental lemma -/

/-- The definitions of the prefix `E₀`, mapped into `E`, are related to themselves at their
types. -/
def DefRelP2 (E : Env ζ) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as) : Prop :=
  ∀ {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level 0) {n : Nat}
    (Δ : Ctx ζ 0 0 n), E[Δ] ⊢ ok →
    VOut2 E Δ ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
      ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
      ((E.get (η.map p.sigs)).defValue{ls}.wkClosed) ((E.get (η.map p.sigs)).defValue{ls}.wkClosed)

/-- Validity of `e₁ ≡ e₂ : t` in a prefix `E₀` mapped into `E` by `p`: both sides are related
at every pair of related substitutions. -/
def ValidP (E : Env ζ) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as) {n : Nat} (Γ : Ctx ζ₀ 0 0 n)
    (e₁ e₂ t : Expr ζ₀ 0 n) : Prop :=
  ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (σ σ' : Subst ζ 0 n m), SemSubEq2 E Δ (Γ.map p.sigs) σ σ' →
    VOut2 E Δ ((t.map p.sigs).subst σ) ((t.map p.sigs).subst σ') ((e₁.map p.sigs).subst σ)
      ((e₂.map p.sigs).subst σ')

/-- The ordinary fields of the block are parameters: no structure constructor, and each ordinary
field's type is a parameter whose type is a sort below the block's level (`List α`, `Option α`,
`Sum α β`). -/
def ParamFields {ι : IndSig} (I : Inductive ζ₀ ι) (ls : Fin ι.nlevels → Level 0) : Prop :=
  (∀ s c, ¬ I.IsStructure s c) ∧
    ∀ s c (f : Fin (ι.ctors s c).nfields), ∃ (q : Fin ι.nparams) (lq : Level ι.nlevels),
      ((I.ctors s c).ordinary f).type = .var (Fin.castAdd f.val q) ∧
      I.params.entry (Nat.zero_le q.val) q.isLt = .sort lq ∧ lq{ls} ≤ I.level{ls}

/-- A sort without indices whose constructors have no ordinary and no recursive fields (`Bool`,
`Unit`, enumerations, `True`). -/
def NullarySort (ι : IndSig) (s : Fin ι.nsorts) : Prop :=
  ι.nindices s = 0 ∧ ∀ c, (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0

/-- A sort without indices whose constructors have at most one ordinary field and no recursive
field, of a block without structure constructor (`Option α`, `Sum α β`). -/
def UnarySort {ι : IndSig} (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) : Prop :=
  ι.nindices s = 0 ∧ (∀ c, (ι.ctors s c).nfields ≤ 1 ∧ (ι.ctors s c).nrecFields = 0) ∧
    ∀ c, ¬ I.IsStructure s c

/-- A sort without indices whose constructors have no recursive field, of a block without
structure constructor (`Option α`, `Sum α β`, `OptNat`, blocks of tuples). -/
def FlatSort {ι : IndSig} (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) : Prop :=
  ι.nindices s = 0 ∧ (∀ c, (ι.ctors s c).nrecFields = 0) ∧ ∀ c, ¬ I.IsStructure s c

/-- A structure sort whose ordinary fields are parameters whose types are sorts below the block's
level (`Prod α β`): `ParamFields` at a structure. -/
def ParamStruct {ι : IndSig} (I : Inductive ζ₀ ι) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) : Prop :=
  (∃ c, I.IsStructure s c) ∧
    ∀ c (f : Fin (ι.ctors s c).nfields), ∃ (q : Fin ι.nparams) (lq : Level ι.nlevels),
      ((I.ctors s c).ordinary f).type = .var (Fin.castAdd f.val q) ∧
      I.params.entry (Nat.zero_le q.val) q.isLt = .sort lq ∧ lq{ls} ≤ I.level{ls}

/-- `VarSpine k e`: `e` is a variable under at most `k` λ's. Only such a minor can become a
selector (`Sel`) under a substitution (`VarSpine.of_subst_sel`). -/
inductive VarSpine {ℓ : Nat} : Nat → {n : Nat} → Expr ζ₀ ℓ n → Prop
  | var {k n : Nat} (v : Var n) : VarSpine k (.var v)
  | lam {k n : Nat} (A : Expr ζ₀ ℓ n) (b : Expr ζ₀ ℓ (n + 1)) : VarSpine k b →
      VarSpine (k + 1) (.lam A b)

/-- A structure sort whose minors, at the two sides of a recursor, are not variables under λ's
(`VarSpine`), so that no instance of them is a selector: both recursors reduce by η and ι to
their minors applied to the projections of their majors. -/
def StructNoVar {ι : IndSig} (I : Inductive ζ₀ ι) {n : Nat} (s : Fin ι.nsorts)
    (mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n) : Prop :=
  ∀ c, I.IsStructure s c ∧ ¬ VarSpine (ι.ctors s c).nfields (mins₁ s c) ∧
    ¬ VarSpine (ι.ctors s c).nfields (mins₂ s c)

/-- A block without indices, without structure constructor, whose recursive fields have arity `0`
(`Nat`, `List α`, binary trees, mutual blocks of such sorts): its recursors are
`recr_recSort_valid` (`Norm3RecSort.lean`). -/
def RecSort {ι : IndSig} (I : Inductive ζ₀ ι) : Prop :=
  (∀ s, ι.nindices s = 0) ∧ (∀ s c f, (ι.ctors s c).recursiveArity f = 0) ∧
    ∀ s c, ¬ I.IsStructure s c

/-- Parameters `qs`, `qs'` related at the parameter types of the left side. -/
def ParRelL (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    {k : Nat} (Θ : Ctx ζ 0 0 k) (qs qs' : Fin ι.nparams → Expr ζ 0 k) : Prop :=
  ∀ q, ∃ (K : Nat) (P : Expr ζ 0 k → Expr ζ 0 k → Prop),
    TyB2 E K Θ (I.paramType ls qs q) P ∧ P (qs q) (qs' q)

/-- **The field types of the block `η` are related**: at parameters related at the left
parameter types, and at fields related (before `f`) at the left field types, the types of field
`f` on both sides are reducible with one relation, below the block's level. -/
def FieldTyRel (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) : Prop :=
  ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (qs qs' : Fin ι.nparams → Expr ζ 0 k), E[Θ] ⊢ ok →
    ParRelL E (E.get η).block ls Θ qs qs' →
    ∀ s c f (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 k),
      (∀ g : Fin (ι.ctors s c).nfields, g.val < f.val →
        ∃ (K : Nat) (P : Expr ζ 0 k → Expr ζ 0 k → Prop),
          TyB2 E K Θ (fieldTy E η s c ls qs fds g) P ∧ P (fds g) (fds' g)) →
      ∃ P, TyB2 E (lev (E.get η).block.level{ls}) Θ (fieldTy E η s c ls qs fds f) P ∧
        TyB2 E (lev (E.get η).block.level{ls}) Θ (fieldTy E η s c ls qs' fds' f) P

/-- The field types of the blocks of the prefix `E₀`, mapped into `E` by `p`, are related
(`FieldTyRel`), at the blocks of level other than `0` with an ordinary field that is not a
parameter, other than the structures whose fields are parameters. -/
def FieldTyRelAt (E : Env ζ) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as) : Prop :=
  ∀ {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0},
    ¬ ((E₀.get η).block.level{ls} = .zero ∨ ∀ s c, (ι.ctors s c).nfields = 0) →
    ¬ ParamFields (E₀.get η).block ls → ¬ ParamStruct (E₀.get η).block ls s →
    FieldTyRel E (η.map p.sigs) ls

/-- **The open steps of the recursor rule**: parts of Metalean's `recrDF` preserve validity (in
every prefix of `E` whose definitions are valid). -/
structure IndRecrValid (E : Env ζ) : Prop where
  /-- Recursors with a motive not into `Prop` of blocks of level other than `0`, at sorts with a
  constructor that has fields or with indices, other than the `FlatSort`s, the structures and the
  sorts of `RecSort` blocks (`recrDF`, `l ≠ 0`; the case `l = 0` is `recrDF_prop_valid`, sorts
  without constructors `recr_empty_valid`, sorts without indices whose constructors have no
  fields `recr_nullary_valid`, sorts without indices of blocks without structure constructor
  whose constructors have no recursive field `recr_flat_valid`, structures `recr_struct_valid`,
  blocks without indices whose recursive fields have arity `0` `recr_recSort_valid`): sorts of
  blocks with indices or with a recursive field of positive arity. -/
  recrDF : ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as), DefRelP2 E p →
    ∀ {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
      {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
      {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
      {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n},
      (E₀.get η).block.RecAllowed l → l ≠ .zero → (E₀.get η).block.level{ls} ≠ .zero →
      0 < ι.nctors s → ¬ NullarySort ι s → ¬ FlatSort (E₀.get η).block s →
      ¬ (∀ c, (E₀.get η).block.IsStructure s c) → ¬ RecSort (E₀.get η).block →
      E₀[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
        Inductive.motiveResult (ms₁ s) is₁ maj₁ →
      (∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q)) →
      (∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s)) →
      (∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
        ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
      (∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) →
      ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
      ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
        (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
      ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
        (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  /-- Large eliminations of propositions at sorts with a constructor, other than structures
  (`recrDF` for a block of level `0` and a motive not into `Prop`; `RecAllowed` makes the block a
  subsingleton; sorts without constructors are `recr_empty_valid`, structures
  `recr_propStruct_valid`): subsingleton propositions with a constructor that are not
  structures, which `EtaCover` excludes. -/
  recrDFProp : ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as), DefRelP2 E p →
    ∀ {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
      {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
      {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
      {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n},
      (E₀.get η).block.RecAllowed l → l ≠ .zero → (E₀.get η).block.level{ls} = .zero →
      0 < ι.nctors s → ¬ (∀ c, (E₀.get η).block.IsStructure s c) →
      E₀[Γ] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
        Inductive.motiveResult (ms₁ s) is₁ maj₁ →
      (∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q)) →
      (∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s)) →
      (∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
        ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
      (∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) →
      ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
      ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
        (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l) →
      ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
        (Inductive.motiveResult (ms₁ s) is₁ maj₁)

/-- **The hypotheses of the fundamental lemma**: `IndRecrValid` and the relation of the field
types of the blocks of every prefix of `E` whose definitions are valid (the latter proved from the
former by `indRulesValid_of_recr`, `Norm3IndDFRec.lean`). -/
structure IndRulesValid (E : Env ζ) : Prop extends IndRecrValid E where
  /-- The field types of blocks of level other than `0` with an ordinary field that is not a
  parameter, other than the structures whose fields are parameters, are related (`FieldTyRel`).
  From it the rule `indDF` at these blocks is `indDF_fieldTyRel_valid_all` (`Norm3IndDF.lean`);
  the other blocks are `indDF_simple_valid`, `indDF_param_valid` and
  `indDF_paramStruct_valid`. -/
  fieldTyRel : ∀ {ζ₀ : Sigs} {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as), DefRelP2 E p → FieldTyRelAt E p

/-- **Validity of `ctorDF`** over signatures whose recursive fields have arity `0`. -/
theorem ctorDF_valid {E : Env ζ} (hE : EnvWF E)
    (har : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)) s c f, (ι.ctors s c).recursiveArity f = 0)
    {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ₀ 0 n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₀ 0 n}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level 0}
    {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0}
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihfds : ∀ f, ValidP E p Γ (fds₁ f) (fds₂ f)
      ((((E₀.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihrec : ∀ f, ValidP E p Γ (recFds₁ f) (recFds₂ f)
      ((((E₀.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁)))
    (ihfe : ∀ f, ValidP E p Γ (((E₀.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f)
      (((E₀.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort (fieldLevels f)))
    (ihre : ∀ f, ValidP E p Γ (((E₀.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f)
      (((E₀.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f)
      (.sort (recFieldLevels f)))
    (ihind : ValidP E p Γ (.ind η s ls ps₁ (((E₀.get η).block.ctors s c).targetIndex ls ps₁ fds₁))
      (.ind η s ls ps₂ (((E₀.get η).block.ctors s c).targetIndex ls ps₂ fds₂))
      (.sort (E₀.get η).block.level{ls})) :
    ValidP E p Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E₀.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  intro m Δ σ σ' hs
  have D : E[Δ] ⊢ ((Expr.ctor η s c ls ps₁ fds₁ recFds₁).map p.sigs).subst σ ≡
      ((Expr.ctor η s c ls ps₂ fds₂ recFds₂).map p.sigs).subst σ' :
      ((Expr.ind η s ls ps₁ (((E₀.get η).block.ctors s c).targetIndex ls ps₁ fds₁)).map
        p.sigs).subst σ := by
    have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
      rw [Env.get_map, Entry.block_map]
    have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
      fun q => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
    have e2 : ∀ f, E[Δ] ⊢ ((fds₁ f).map p.sigs).subst σ ≡ ((fds₂ f).map p.sigs).subst σ' :
        ((((E.get (η.map p.sigs)).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => ((ps₁ q).map p.sigs).subst σ)
            fun previous : Fin f.val => ((fds₁ (previous.castLE f.isLt.le)).map p.sigs).subst σ)) :=
      fun f => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihfds f Δ σ σ' hs).typed_left
    have e3 : ∀ f, E[Δ] ⊢ ((recFds₁ f).map p.sigs).subst σ ≡ ((recFds₂ f).map p.sigs).subst σ' :
        (((E.get (η.map p.sigs)).block.ctors s c).recursive f).instantiatedType (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ)
          (Fin.append (fun q => ((ps₁ q).map p.sigs).subst σ)
            fun g => ((fds₁ g).map p.sigs).subst σ) :=
      fun f => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihrec f Δ σ σ' hs).typed_left
    have e4 : ∀ f, E[Δ] ⊢ ((E.get (η.map p.sigs)).block.ctors s c).ordinaryFieldExpr ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) (fun g => ((fds₁ g).map p.sigs).subst σ) f ≡
        ((E.get (η.map p.sigs)).block.ctors s c).ordinaryFieldExpr ls
          (fun q => ((ps₂ q).map p.sigs).subst σ') (fun g => ((fds₂ g).map p.sigs).subst σ') f :
        .sort (fieldLevels f) :=
      fun f => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihfe f Δ σ σ' hs).typed_left
    have e5 : ∀ f, E[Δ] ⊢ ((E.get (η.map p.sigs)).block.ctors s c).recursiveFieldExpr
          (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) (fun g => ((fds₁ g).map p.sigs).subst σ) f ≡
        ((E.get (η.map p.sigs)).block.ctors s c).recursiveFieldExpr (η.map p.sigs) ls
          (fun q => ((ps₂ q).map p.sigs).subst σ') (fun g => ((fds₂ g).map p.sigs).subst σ') f :
        .sort (recFieldLevels f) :=
      fun f => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihre f Δ σ σ' hs).typed_left
    have e6 : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
          (((E.get (η.map p.sigs)).block.ctors s c).targetIndex ls
            (fun q => ((ps₁ q).map p.sigs).subst σ) (fun g => ((fds₁ g).map p.sigs).subst σ)) ≡
        .ind (η.map p.sigs) s ls (fun q => ((ps₂ q).map p.sigs).subst σ')
          (((E.get (η.map p.sigs)).block.ctors s c).targetIndex ls
            (fun q => ((ps₂ q).map p.sigs).subst σ') (fun g => ((fds₂ g).map p.sigs).subst σ')) :
        .sort (E.get (η.map p.sigs)).block.level{ls} := by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihind Δ σ σ' hs).typed_left
    have hD := Defeq.ctorDF e1 e2 e3 e4 e5 e6
    rw [hblk] at hD
    simpa [Inductive.map, Ctor.map, Field.map] using hD
  have hL := VOut2.left_refl hE hs.1 (ihind Δ σ σ' hs) (ihind Δ σ' σ' (hs.refl' hE))
  obtain ⟨_, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst] at hR D ⊢
  refine ctor_rel hE hs.1 hR D (fun f => ?_) (fun f => ?_)
  · obtain ⟨K', Q, h1, _, h3⟩ := ihfds f Δ σ σ' hs
    rw [fieldTy_map_subst] at h1
    exact ⟨K', Q, h1, h3⟩
  · obtain ⟨is', hrec⟩ := RecField.instantiatedType_of_arity_eq_zero
      (((E₀.get η).block.ctors s c).recursive f) (har (η.map p.sigs) s c f) η ls ps₁
      (Fin.append ps₁ fds₁)
    have h := ihrec f Δ σ σ' hs
    rw [hrec] at h
    obtain ⟨K', Q, h1, _, h3⟩ := h
    simp only [Expr.map, Expr.subst] at h1
    exact ⟨K', Q, _, h1, h3⟩

/-- **Validity of `etaStruct`**: η for structures preserves validity. At each pair of related
substitutions the substituted instance of the rule's derivation is the η-equation at the
substituted major, and `eta_rel` relates its left side to the major's partner. -/
theorem etaStruct_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ₀ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj : Expr ζ₀ 0 n}
    (h : (E₀.get η).block.IsStructure s c)
    (hd : E₀[Γ] ⊢ h.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps is)
    (ihmaj : ValidP E p Γ maj maj (.ind η s ls ps is)) :
    ValidP E p Γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is) := by
  intro m Δ σ σ' hs
  have D := (hd.map p).substitution hs.substWF
  obtain ⟨K, P, hT, hT', hP⟩ := ihmaj Δ σ σ' hs
  refine ⟨K, P, hT, hT', ?_⟩
  simp only [rebuildTerm_map_env, Inductive.IsStructure.rebuildTerm_subst, Expr.map,
    Expr.subst] at D hT hT' hP ⊢
  exact eta_rel hE hs.1 _ hT D hP

/-- **Validity of `recrDF` for small elimination** (motive into `Prop`): the result type is a
proposition, whose relation is `≡`. -/
theorem recrDF_prop_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hal : (E₀.get η).block.RecAllowed (Level.zero : Level 0))
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ .zero s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort .zero)) :
    ValidP E p Γ (.recr η s ls .zero ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls .zero ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have D : E[Δ] ⊢ ((Expr.recr η s ls .zero ps₁ ms₁ mins₁ is₁ maj₁).map p.sigs).subst σ ≡
      ((Expr.recr η s ls .zero ps₂ ms₂ mins₂ is₂ maj₂).map p.sigs).subst σ' :
      ((Inductive.motiveResult (ms₁ s) is₁ maj₁).map p.sigs).subst σ := by
    have e0 : (E.get (η.map p.sigs)).block.RecAllowed (Level.zero : Level 0) := by
      rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
    have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
      fun q => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
    have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) .zero s :=
      fun s => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
    have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
      fun s c => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
    have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) i :=
      fun i => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
    have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) := by
      simpa using (ihmaj Δ σ σ' hs).typed_left
    have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
        Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
          (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort .zero := by
      simpa using (ihres Δ σ σ' hs).typed_left
    have hD := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
    simpa using hD
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  exact ⟨_, R, hR, hR', (TyB2.prop_inv hE hR hs.1 hTT.left _ _).2 D⟩

/-- **Recursors of a sort without constructors are valid**, at every level: over `WHRedX` the major
of such a recursor is never reduced, so the recursor spine is neutral, and two of them with `≡`
components are comparable neutrals, related by reflection. -/
theorem recr_empty_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (h0 : ι.nctors s = 0) (hal : (E₀.get η).block.RecAllowed l)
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
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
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
  have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) i :=
    fun i => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
      Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort l := by
    simpa using (ihres Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', TyB2.reflect hE hR hs.1 ?_ ?_⟩
  · simpa using D
  · simp only [Expr.map, Expr.subst]
    exact ⟨_, _, .refl, .refl, .recrE h0 (fun q => ⟨_, e1 q⟩) (fun s => ⟨_, e2 s⟩)
      (fun s c => ⟨_, e3 s c⟩) (fun i => ⟨_, e4 i⟩) ⟨_, e5⟩⟩

/-- **Validity of `indDF` for blocks of level `0` or without ordinary fields**: the type of a
proposition is related to the types `≡` to it by `≡`; an inductive type without ordinary fields
needs no field relation (`tyB2_fieldless`, `tyB2_struct_fieldless`). -/
theorem indDF_simple_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hsimple : (E₀.get η).block.level{ls} = .zero ∨ ∀ s c, (ι.ctors s c).nfields = 0)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlev : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have D : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ≡
      .ind (η.map p.sigs) s ls (fun q => ((ps₂ q).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') : .sort (E.get (η.map p.sigs)).block.level{ls} := by
    have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
      fun q => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
    have e2 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) i :=
      fun i => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
    exact Defeq.indDF e1 e2
  rw [hlev] at D
  simp only [Expr.map, Expr.subst]
  refine ⟨_, _, tyB2_sort _ (Nat.lt_succ_self _), tyB2_sort _ (Nat.lt_succ_self _), D, ?_,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h) (fun h => by cases h)⟩
  intro k Θ ρ hρ
  have Dρ := hρ.defeq D
  simp only [ren, Expr.subst] at Dρ ⊢
  have hconv := TypeEq.ofDefEq Dρ
  by_cases hL0 : (E₀.get η).block.level{ls} = .zero
  · rw [hL0] at Dρ
    exact ⟨_, tyB2_propT Dρ.left, TyB2.congr (tyB2_propT Dρ.right)
      fun t t' => ⟨fun h => hconv.symm.conv h, fun h => hconv.conv h⟩⟩
  have hnf : ∀ s c, (ι.ctors s c).nfields = 0 := hsimple.resolve_left hL0
  have hl : (E.get (η.map p.sigs)).block.level{ls} ≠ .zero := by rw [hlev]; exact hL0
  rw [← hlev] at Dρ
  by_cases hst : ∃ s' c, (E.get (η.map p.sigs)).block.IsStructure s' c
  · obtain ⟨s', c, hsc⟩ := hst
    have hss := hsc.sort_unique s
    subst hss
    refine ⟨_, tyB2_struct_fieldless Θ _ hsc (hnf _ c) hl (Defeq.ind_typed hE Dρ.left).1 Dρ.left,
      ?_⟩
    exact TyB2.congr (tyB2_struct_fieldless Θ _ hsc (hnf _ c) hl
      (Defeq.ind_typed hE Dρ.right).1 Dρ.right)
      fun t t' => ⟨fun h => hconv.symm.conv h, fun h => hconv.conv h⟩
  · have hns : ∀ s' c, ¬ (E.get (η.map p.sigs)).block.IsStructure s' c :=
      fun s' c h => hst ⟨s', c, h⟩
    refine ⟨_, tyB2_fieldless Θ _ hnf hns hl Dρ.left, ?_⟩
    exact TyB2.congr (tyB2_fieldless Θ _ hnf hns hl Dρ.right)
      fun t t' => ⟨fun h => ⟨hconv.symm.conv h.1, h.2⟩, fun h => ⟨hconv.conv h.1, h.2⟩⟩

/-- **Validity of `indDF` for blocks whose ordinary fields are parameters** (of level other than
`0`, without structure constructor; each ordinary field's type is a parameter whose type is a
sort below the block's level, as in `List α`, `Option α`, `Sum α β`): the field relations are
the parameters' relations, given by their validity. -/
theorem indDF_param_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hlev : (E₀.get η).block.level{ls} ≠ .zero) (hpf : ParamFields (E₀.get η).block ls)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
  obtain ⟨hns, hpar⟩ := hpf
  choose qf lqf hqf using hpar
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have D : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ≡
      .ind (η.map p.sigs) s ls (fun q => ((ps₂ q).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') : .sort (E.get (η.map p.sigs)).block.level{ls} := by
    have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
      fun q => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
    have e2 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) i :=
      fun i => by
        rw [hblk]
        simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
    exact Defeq.indDF e1 e2
  -- the parameters that are field types: related types of their sorts
  have hU : ∀ s c f, UnivB2 E (lqf s c f){ls} Δ (((ps₁ (qf s c f)).map p.sigs).subst σ)
      (((ps₂ (qf s c f)).map p.sigs).subst σ') := by
    intro s c f
    have hv := ihps (qf s c f) Δ σ σ' hs
    have ept : (E₀.get η).block.paramType ls ps₁ (qf s c f) = .sort (lqf s c f){ls} := by
      simp only [Inductive.paramType, (hqf s c f).2.1]
      rfl
    rw [ept] at hv
    simp only [Expr.map, Expr.subst] at hv
    exact (VOut2.sort_inv hE hs.1 hv).2.1
  -- the field types of the mapped block
  have hft : ∀ s c (f : Fin (ι.ctors s c).nfields),
      (((E.get (η.map p.sigs)).block.ctors s c).ordinary f).type =
        .var (Fin.castAdd f.val (qf s c f)) := by
    intro s c f
    rw [hblk]
    simp [Inductive.map, Ctor.map, Field.map, (hqf s c f).1, Expr.map]
  have hns' : ∀ s c, ¬ (E.get (η.map p.sigs)).block.IsStructure s c := by
    intro s c h
    rw [hblk] at h
    exact hns s c ⟨h.sort_unique, h.ctor_unique, h.no_indices, h.no_recursive,
      (Inductive.largeElim_map _ _).mp h.largeElim⟩
  have hl' : (E.get (η.map p.sigs)).block.level{ls} ≠ .zero := by rw [hlevm]; exact hlev
  have hK : ∀ s c f, lev (lqf s c f){ls} ≤ lev (E.get (η.map p.sigs)).block.level{ls} := by
    intro s c f
    rw [hlevm]
    exact (hqf s c f).2.2 _
  simp only [Expr.map, Expr.subst]
  rw [← hlevm]
  refine ⟨_, _, tyB2_sort _ (Nat.lt_succ_self _), tyB2_sort _ (Nat.lt_succ_self _), D, ?_,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h) (fun h => by cases h)⟩
  intro k Θ ρ hρ
  have Dρ := hρ.defeq D
  simp only [ren, Expr.subst] at Dρ ⊢
  have hconv := TypeEq.ofDefEq Dρ
  -- the field relations: those of the parameters
  let PF : KFRel ζ ι k := fun {k'} Θ' ρ' s c _ f t t' => ∃ K P, TyB2 E K Θ'
    (Norm.ren ρ' (Norm.ren ρ (((ps₁ (qf s c f)).map p.sigs).subst σ))) P ∧ P t t'
  have hPF : ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' → ∀ s c f,
      ∃ P, TyB2 E (lev (E.get (η.map p.sigs)).block.level{ls}) Θ'
          (Norm.ren ρ' (Norm.ren ρ (((ps₁ (qf s c f)).map p.sigs).subst σ))) P ∧
        TyB2 E (lev (E.get (η.map p.sigs)).block.level{ls}) Θ'
          (Norm.ren ρ' (Norm.ren ρ (((ps₂ (qf s c f)).map p.sigs).subst σ'))) P ∧
        ∀ fds t t', P t t' ↔ PF Θ' ρ' s c fds f t t' := by
    intro k' Θ' ρ' hρ' s c f
    obtain ⟨P, h1, h2⟩ := hU s c f Θ' (Ren.comp ρ' ρ) (hρ'.comp hρ)
    rw [← ren_ren] at h1 h2
    refine ⟨P, TyB2.cumul (hK s c f) h1, TyB2.cumul (hK s c f) h2, fun _ t t' =>
      ⟨fun h => ⟨_, _, h1, h⟩, fun ⟨K', P', h', hP'⟩ => (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩⟩
  have hF : ∀ (ps : Fin ι.nparams → Expr ζ 0 m) (j : Bool),
      (ps = if j then (fun q => ((ps₁ q).map p.sigs).subst σ)
        else (fun q => ((ps₂ q).map p.sigs).subst σ')) →
      ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' →
        ∀ s c f (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 k'), PreRel (PF Θ' ρ') s c fds fds f →
          TyB2U E (lev (E.get (η.map p.sigs)).block.level{ls})
            (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Θ'
            (fieldTy E (η.map p.sigs) s c ls (fun q => Norm.ren ρ' (Norm.ren ρ (ps q))) fds f)
            (PF Θ' ρ' s c fds f) := by
    intro ps j hps k' Θ' ρ' hρ' s c f fds _
    rw [fieldTy_param (hft s c f)]
    obtain ⟨P, h1, h2, hP⟩ := hPF Θ' ρ' hρ' s c f
    rw [← TyB2_eq]
    cases j with
    | true => subst hps; exact TyB2.congr h1 (hP fds)
    | false => subst hps; exact TyB2.congr h2 (hP fds)
  let X : Expr ζ 0 k := .ind (η.map p.sigs) s ls
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (ps₁ i))))
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (is₁ i))))
  refine ⟨fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t', ?_, ?_⟩
  · rw [TyB2_eq]
    exact .ind PF hns' hl' Dρ.left .refl (hF _ true rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl)
      fun _ _ => Iff.rfl
  · have h := TyB2.congr (P := fun t t' => E[Θ] ⊢ t ≡ t' : _ ∧
        IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t')
      (by rw [TyB2_eq]
          exact .ind PF hns' hl' Dρ.right .refl (hF _ false rfl)
            (fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) fun _ _ => Iff.rfl)
      (Q := fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t')
      fun t t' => ⟨fun h => ⟨hconv.symm.conv h.1, h.2⟩, fun h => ⟨hconv.conv h.1, h.2⟩⟩
    exact h

end NaturalModel.Norm
