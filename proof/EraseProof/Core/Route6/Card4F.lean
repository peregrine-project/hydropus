import EraseProof.Core.Route6.Card4L
import EraseProof.Core.Route6.Strengthen1
import EraseProof.Core.Route6.Card3V
import EraseProof.Bridge.SatTyped

/-!
# A constructor's field telescope in Lean's order is inhabited

`ctor_type_teleTypeEq_of_lookup` gives the translated binders `Θ` of a constructor's Lean
type binderwise convertible to Metalean's parameters followed by the constructor's fields in
Lean's order (`Frontend.ctorTerm`'s telescope). Here the telescope is closed at the parameters of
a recursor node:

* `paramsTele_inhabited`: for a telescope `F` over the block's parameters with
  `TeleTypeEq E .nil (params{ls} ++ F) Θ` and parameters `ps` typed as the recursor's
  (`Inductive.paramType`), a substitution well typed for `params{ls} ++ F` that sends the
  parameters to `ps`, given at each field position an inhabitant of the binder of `Θ` or of `F`
  at every substitution of the earlier binders that sends the parameters to `ps`
  (`TeleTypeEq.exists_subst_inv`).
* `sortEntry_inhabited`: a binder of `Θ` that is a sort at a level of `SortInhI` is inhabited at
  every substitution (the case of an ordinary field whose Lean type is such a sort);
  `IndInh`, `EntryInh`, `entryInh_inhabited`: the same for an inductive type whose sort has a
  value at all typed parameters (`indInh_of_nullary`: a sort without indices that has a
  constructor without fields), and for a `Π`-type into such a binder.
* `recFieldEntry_typed`, `permEntry_subst`, `ctorTele_inhabited`: the constructor's telescope in
  Lean's order is inhabited at the recursor's parameters; `ordinary_of_leanSubst`: the passage
  from Lean's order to Metalean's.

Counterpart: none in MetaRocq (PCUIC keeps constructor arguments in declaration order and has no
separate recursor node); the telescope substitution is `subslet` of `MR P/PCUICTyping.v`.
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- **A telescope over the block's parameters is inhabited at the parameters of a recursor**,
given inhabitants of its field binders (on either side of the binderwise conversion to `Θ`). -/
theorem paramsTele_inhabited {ι : IndSig} (I : Inductive ζ ι) {ℓ n k : Nat}
    {ls : Fin ι.nlevels → Level ℓ} {F : Ctx ζ ℓ ι.nparams (ι.nparams + k)}
    {Θ : Ctx ζ ℓ 0 (ι.nparams + k)} (hΘ : TeleTypeEq E .nil (I.params{ls} ++ F) Θ)
    {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p)
    (hfld : ∀ (j : Nat) (hj : j < k) (σ : Subst ζ ℓ (ι.nparams + j) n),
      (∀ (v : Fin (ι.nparams + j)) (hv : v.val < ι.nparams), σ v = ps ⟨v.val, hv⟩) →
      (∃ u, E[Γ] ⊢ (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)).subst σ : .sort u) →
      ∃ x, (E[Γ] ⊢ x : (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)).subst σ) ∨
        (E[Γ] ⊢ x : (F.entry (p := ι.nparams + j) (by omega) (by omega)).subst σ)) :
    ∃ τ : Subst ζ ℓ (ι.nparams + k) n,
      E[Γ] ⊢ τ ⊣ (.nil : Ctx ζ ℓ 0 0) ++ (I.params{ls} ++ F) ∧
        ∀ (v : Fin (ι.nparams + k)) (hv : v.val < ι.nparams), τ v = ps ⟨v.val, hv⟩ := by
  refine TeleTypeEq.exists_subst_inv (Γ₀ := (.nil : Ctx ζ ℓ 0 0)) (σ₀ := fun v => v.elim0)
    (Inv := fun p σ => ∀ (v : Fin p) (hv : v.val < ι.nparams), σ v = ps ⟨v.val, hv⟩)
    (fun v => v.elim0) (fun v => v.elim0) hΘ ?_
  intro p hn hp σ hinv hty
  by_cases hpa : p < ι.nparams
  · refine ⟨ps ⟨p, hpa⟩, .inr ?_, ?_⟩
    · rw [Ctx.entry_append_left _ _ _ hpa, ← Ctx.entry_instL]
      have h := hps ⟨p, hpa⟩
      unfold Inductive.paramType at h
      convert h using 2
      funext previous
      exact hinv _ _
    · intro v hv
      cases v using Fin.lastCases with
      | last => rw [Subst.extend_last]; rfl
      | cast v => rw [Subst.extend_castSucc]; exact hinv v hv
  · obtain ⟨j, rfl⟩ : ∃ j, p = ι.nparams + j := ⟨p - ι.nparams, by omega⟩
    obtain ⟨x, hx⟩ := hfld j (by omega) σ hinv hty
    refine ⟨x, ?_, ?_⟩
    · rcases hx with hx | hx
      · exact .inl hx
      · refine .inr ?_
        rw [Ctx.entry_append_right _ _ _ (by omega) _]
        exact hx
    · intro v hv
      cases v using Fin.lastCases with
      | last => exact absurd hv (by simp)
      | cast v => rw [Subst.extend_castSucc]; exact hinv v hv

/-- **A binder that is a sort at a level of `SortInhI` is inhabited at every substitution.** -/
theorem sortEntry_inhabited {ℓ n p : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    (hu : NaturalModel.AdeqUni.Strengthen1.SortInhI u) {A : Expr ζ ℓ p} (hA : A = .sort u)
    (σ : Subst ζ ℓ p n) : ∃ x, E[Γ] ⊢ x : A.subst σ := by
  subst hA
  exact NaturalModel.AdeqUni.Strengthen1.sortI_inhabited (E := E) hu (Γ := Γ)

/-- **An inductive sort has a value at all typed parameters at which the parameters of `R` that
are types are inhabited** (and any indices: the predicate holds only of sorts without indices or
with values at every index). -/
def IndInh (E : Env ζ) {ι' : IndSig} (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts)
    (R : Fin ι'.nparams → Prop) : Prop :=
  ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr ζ ℓ n) (is : Fin (ι'.nindices s') → Expr ζ ℓ n),
    E[Γ] ⊢ ok → (∀ p, E[Γ] ⊢ ps p : (E.get η').block.paramType ls ps p) →
    (∀ p, R p → (∃ u, E[Γ] ⊢ ps p : .sort u) → ∃ x, E[Γ] ⊢ x : ps p) →
    ∃ x, E[Γ] ⊢ x : .ind η' s' ls ps is

/-- An inductive sort without indices that has a constructor without fields has a value at all
typed parameters (`ctor_nullary_typed`). -/
theorem indInh_of_nullary (hE : EnvWF E) {ι' : IndSig} (η' : Head ζ (.inductive ι'))
    (s' : Fin ι'.nsorts) (c' : Fin (ι'.nctors s')) (hni : ι'.nindices s' = 0)
    (hf : (ι'.ctors s' c').nfields = 0) (hr : (ι'.ctors s' c').nrecFields = 0)
    (R : Fin ι'.nparams → Prop) : IndInh E η' s' R := by
  intro ℓ n Γ ls ps is _ hps _
  have his : is = fun i => absurd i.isLt (by omega) := funext fun i => absurd i.isLt (by omega)
  rw [his]
  exact ⟨_, ctor_nullary_typed hE η' s' c' ls ps hps hf hr hni⟩

/-- **The binders that the field telescope's inhabitation covers**: a sort at a level of
`SortInhI`, an inductive type whose sort has a value at all typed parameters (`IndInh`: as
`Bool`, `Nat`, `PUnit`, `List α`, `Option α` by `indInh_of_nullary`), a `Π`-type into such a
binder, or a defined constant whose value is such a binder (`Unit`, a type abbreviation). -/
inductive EntryInh (E : Env ζ) : {ℓ p : Nat} → Expr ζ ℓ p → Prop
  | sort {ℓ p : Nat} {u : Level ℓ} : NaturalModel.AdeqUni.Strengthen1.SortInhI u →
      EntryInh E (.sort u : Expr ζ ℓ p)
  | ind {ℓ p : Nat} {ι' : IndSig} (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts)
      (ls' : Fin ι'.nlevels → Level ℓ) (ps' : Fin ι'.nparams → Expr ζ ℓ p)
      (is' : Fin (ι'.nindices s') → Expr ζ ℓ p) (R : Fin ι'.nparams → Prop) :
      IndInh E η' s' R → (∀ q, R q → EntryInh E (ps' q)) → EntryInh E (.ind η' s' ls' ps' is')
  | pi {ℓ p : Nat} (A : Expr ζ ℓ p) {B : Expr ζ ℓ (p + 1)} :
      EntryInh E B → EntryInh E (.forallE A B)
  | delta {ℓ p nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level ℓ) :
      EntryInh E ((E.get η).defValue{ls} : Expr ζ ℓ 0) → EntryInh E (.const η ls : Expr ζ ℓ p)

/-- **An `EntryInh` binder is inhabited at every substitution at which it is a type**
(`sortEntry_inhabited`; `IndInh` at the parameters of the substituted type, typed by `ind_inv`
and `Inductive.paramType_conv`; a `λ` over the inhabitant of the codomain). -/
theorem entryInh_inhabited (hE : EnvWF E) {ℓ p : Nat} {A : Expr ζ ℓ p} (h : EntryInh E A) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} (σ : Subst ζ ℓ p n), E[Γ] ⊢ ok →
      (∃ u, E[Γ] ⊢ A.subst σ : .sort u) → ∃ x, E[Γ] ⊢ x : A.subst σ := by
  induction h with
  | sort hI => intro n Γ σ _ _; exact sortEntry_inhabited hI rfl σ
  | ind η' s' ls' ps' is' R hI _ ih =>
    intro n Γ σ hΓ hty
    obtain ⟨u, hty⟩ := hty
    simp only [Expr.subst] at hty ⊢
    obtain ⟨ps₀, is₀, hps, -, -⟩ := hty.ind_inv
    exact hI _ _ _ hΓ (fun q => Inductive.paramType_conv (hE.entryWF η').block q hps)
      (fun q hR hty' => ih q hR σ hΓ hty')
  | pi A _ ih =>
    intro n Γ σ hΓ hty
    obtain ⟨u, hty⟩ := hty
    simp only [Expr.subst] at hty ⊢
    obtain ⟨l₁, l₂, hA, hB, -⟩ := hty.forallE_ty_inv
    obtain ⟨x, hx⟩ := ih _ (.snoc hΓ ⟨_, hA⟩) ⟨_, hB⟩
    exact ⟨.lam _ x, .lamDF hA hB hB hx hx⟩
  | delta η ls _ ih =>
    intro n Γ σ hΓ hty
    obtain ⟨u, hty⟩ := hty
    simp only [Expr.subst] at hty ⊢
    have hd := WHRed.defeq hE .delta hΓ hty
    obtain ⟨x, hx⟩ := ih (fun v => v.elim0) hΓ ⟨u, by rw [Expr.subst_closed]; exact hd.right⟩
    rw [Expr.subst_closed] at hx
    exact ⟨x, (TypeEq.ofDefEq hd).symm.conv hx⟩

/-- `SortInhI` is stable under the instantiation of universe parameters. -/
theorem sortInhI_instL {ℓ ℓ' : Nat} (ls' : Param ℓ → Level ℓ') {u : Level ℓ}
    (hu : NaturalModel.AdeqUni.Strengthen1.SortInhI u) :
    NaturalModel.AdeqUni.Strengthen1.SortInhI (u{ls'}) := by
  induction hu with
  | zero => exact .zero
  | succ v => rw [Level.inst_succ]; exact .succ _
  | imax _ _ iha ihb => rw [Level.inst_imax]; exact .imax iha ihb

/-- `EntryInh` is stable under the instantiation of universe parameters. -/
theorem EntryInh.instL {ℓ ℓ' p : Nat} (ls₂ : Param ℓ → Level ℓ') {A : Expr ζ ℓ p}
    (h : EntryInh E A) : EntryInh E (A{ls₂}) := by
  induction h with
  | sort hI => exact .sort (sortInhI_instL ls₂ hI)
  | ind η' s' ls' ps' is' R hI _ ih => exact .ind η' s' _ _ _ R hI (fun q hR => ih q hR)
  | pi A _ ih => exact .pi _ ih
  | delta η ls _ ih =>
    refine .delta η _ ?_
    rw [Expr.instL_instL] at ih
    exact ih

/-- **The binders of a constructor's telescope that its inhabitation covers, relative to the
parameters `R`**: a binder in `EntryInh`, or the variable of a parameter of `R`. -/
def FieldInhR (E : Env ζ) {ℓ np p : Nat} (R : Fin np → Prop) (A : Expr ζ ℓ p) : Prop :=
  EntryInh E A ∨ ∃ (v : Fin p) (hv : v.val < np), A = .var v ∧ R ⟨v.val, hv⟩

/-- `FieldInhR` is stable under the instantiation of universe parameters. -/
theorem FieldInhR.instL {ℓ ℓ' np p : Nat} (ls₂ : Param ℓ → Level ℓ') {R : Fin np → Prop}
    {A : Expr ζ ℓ p} (h : FieldInhR E R A) : FieldInhR E R (A{ls₂}) := by
  rcases h with h | ⟨v, hv, rfl, hR⟩
  · exact .inl (h.instL ls₂)
  · exact .inr ⟨v, hv, rfl, hR⟩

/-- **A recursive field's binder in Metalean's field telescope is inhabited by a value of the
inductive**, at every substitution that sends the parameters to `ps` (arity zero, no indices:
`typed_instantiatedType_of_arity0`; the binder is the field's instantiated type weakened past the
earlier recursive fields, `Ctor.recursiveFieldTeleAux`). -/
theorem recFieldEntry_typed {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ℓ n : Nat} {ls : Fin ι.nlevels → Level ℓ} {Γ : Ctx ζ ℓ 0 n}
    {ps : Fin ι.nparams → Expr ζ ℓ n} (r : Fin (ι.ctors s c).nrecFields)
    (harity : (ι.ctors s c).recursiveArity r = 0)
    (hni : ι.nindices ((ι.ctors s c).recursiveTarget r) = 0) {x : Expr ζ ℓ n}
    (hx : E[Γ] ⊢ x : .ind η ((ι.ctors s c).recursiveTarget r) ls ps
      (fun i => absurd i.isLt (by omega)))
    (p : Nat) (hp : p = ι.nparams + (ι.ctors s c).nfields + r.val) (h1 : ι.nparams ≤ p)
    (h2 : p < ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
    (σ' : Subst ζ ℓ p n) (hσ' : ∀ i : Fin ι.nparams, σ' ⟨i.val, by omega⟩ = ps i) :
    E[Γ] ⊢ x : ((((E.get η).block.ctors s c).fieldTele η ls fun p => .var p).entry
      (p := p) h1 h2).subst σ' := by
  subst hp
  unfold Ctor.fieldTele
  rw [Ctx.entry_append_right _ _ _ (by omega) _, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
    Expr.wkN_eq_rename, Expr.rename_subst, RecField.instantiatedType_subst]
  refine typed_instantiatedType_of_arity0 _ harity hni ls _ _ ?_
  convert hx using 2
  funext i
  simp only [Subst.precomp, Ren.wkN, Expr.wkN_eq_rename, Expr.rename, Expr.subst]
  exact hσ' i

/-- **An entry of a permuted telescope under a substitution** (`Ctx.permute?`): entry `j` of the
permuted telescope `F` at `σ` is the entry `π j` of the original telescope at any substitution
`σ'` that agrees with `σ` along the permutation's renaming (`SatTyped.permuteAux?_entry`,
`SatTyped.rename?_subst`). -/
theorem permEntry_subst {ℓ a b k : Nat} (hb : b = a + k) {π πinv : Fin k → Option (Fin k)}
    {Δ : Ctx ζ ℓ a b} {F : Ctx ζ ℓ a (a + k)} (hperm : Ctx.permute? hb π πinv Δ = some F)
    (j : Nat) (hj : j < k) {n : Nat} (σ : Subst ζ ℓ (a + j) n) :
    ∃ o : Fin k, π ⟨j, hj⟩ = some o ∧ ∀ σ' : Subst ζ ℓ (a + o.val) n,
      (∀ v w, Ctx.permuteMap? a j πinv o v = some w → σ w = σ' v) →
      (F.entry (p := a + j) (by omega) (by omega)).subst σ =
        (Δ.entry (p := a + o.val) (by omega) (by omega)).subst σ' := by
  obtain ⟨o, ho, hren⟩ :=
    EraseProof.SatTyped.permuteAux?_entry hb π πinv Δ k (Nat.le_refl k) hperm j hj
  exact ⟨o, ho, fun σ' h => EraseProof.SatTyped.rename?_subst _ h hren⟩

/-- **A constructor's field telescope in Lean's order is inhabited at the parameters of a
recursor.** For the telescope `fields'` of `Frontend.ctorTerm` (the field telescope permuted to
Lean's order) with `TeleTypeEq E .nil (params{ls} ++ fields') Θ`: when the block has no indices,
the constructor's recursive fields have arity zero, every sort has a value `v` at the parameters
`ps` (asked only of a constructor with a recursive field), and the binder of `Θ` at the Lean
position of every ordinary field is in `FieldInhR` (in `EntryInh`, or the variable of a parameter
of `R`, which are inhabited where they are types), there is a substitution well typed for
`params{ls} ++ fields'` that sends the
parameters to `ps`. -/
theorem ctorTele_inhabited (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {R : Fin ι.nparams → Prop}
    {c : Fin (ι.nctors s)} {ℓ n : Nat} {ls : Fin ι.nlevels → Level ℓ}
    {π πinv : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
      Option (Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    {fields' : Ctx ζ ℓ ι.nparams
      (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hperm : Ctx.permute? (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
      (Nat.add_assoc _ _ _) π πinv (((E.get η).block.ctors s c).fieldTele η ls fun p => .var p) =
        some fields')
    {Θ : Ctx ζ ℓ 0 (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hΘ : TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ)
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ f, (ι.ctors s c).recursiveArity f = 0)
    (v : Fin ι.nsorts → Expr ζ ℓ n)
    (hv : 0 < (ι.ctors s c).nrecFields → ∀ s₁, E[Γ] ⊢ v s₁ :
      .ind η s₁ ls ps (fun i => absurd i.isLt (by have := hni s₁; omega)))
    (hsort : ∀ (j : Nat) (hj : j < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
      (o : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)), π ⟨j, hj⟩ = some o →
      o.val < (ι.ctors s c).nfields →
      FieldInhR E R (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)))
    (hR : ∀ w, R w → (∃ u, E[Γ] ⊢ ps w : .sort u) → ∃ x, E[Γ] ⊢ x : ps w) :
    ∃ τ : Subst ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) n,
      E[Γ] ⊢ τ ⊣ (.nil : Ctx ζ ℓ 0 0) ++ ((E.get η).block.params{ls} ++ fields') ∧
        ∀ (w : Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
          (hw : w.val < ι.nparams), τ w = ps ⟨w.val, hw⟩ := by
  refine paramsTele_inhabited _ hΘ hps fun j hj σ hσ hty => ?_
  obtain ⟨o, ho, hsub⟩ := permEntry_subst _ hperm j hj σ
  by_cases hor : o.val < (ι.ctors s c).nfields
  · rcases hsort j hj o ho hor with hA | ⟨v, hv, hent, hRv⟩
    · obtain ⟨x, hx⟩ := entryInh_inhabited (Γ := Γ) hE hA σ hΓ hty
      exact ⟨x, .inl hx⟩
    · rw [hent] at hty ⊢
      simp only [Expr.subst] at hty ⊢
      rw [hσ v hv] at hty ⊢
      obtain ⟨x, hx⟩ := hR _ hRv hty
      exact ⟨x, .inl hx⟩
  · have hr : o.val - (ι.ctors s c).nfields < (ι.ctors s c).nrecFields := by
      have := o.isLt; omega
    refine ⟨v ((ι.ctors s c).recursiveTarget ⟨o.val - (ι.ctors s c).nfields, hr⟩), .inr ?_⟩
    rw [hsub (fun w => match Ctx.permuteMap? ι.nparams j πinv o w with
      | some w' => σ w'
      | none => .sort .zero) (fun w w' h => by simp only [h])]
    refine recFieldEntry_typed ⟨o.val - (ι.ctors s c).nfields, hr⟩ (harity _) (hni _)
      (hv (by omega) _)
      (ι.nparams + o.val) (by simp only []; omega) _ _ _ fun i => ?_
    have hi : Ctx.permuteMap? ι.nparams j πinv o ⟨i.val, by omega⟩ = some ⟨i.val, by omega⟩ := by
      simp [Ctx.permuteMap?]
    simp only [hi]
    exact hσ _ _

/-- **From Lean's field order to Metalean's**: a substitution well typed for the parameters and
the field telescope in Lean's order, sending the parameters to `ps`, gives inhabitants of the
ordinary fields in the form of `Route6Inh` (each field's type instantiated by the parameters and
the earlier ordinary inhabitants), when every ordinary field has a Lean position
(`permEntry_subst`, `SatTyped.orderMaps?_inv`, `Ctor.ordinaryFieldTeleAux_entry`). -/
theorem ordinary_of_leanSubst {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ℓ n : Nat} {ls : Fin ι.nlevels → Level ℓ} {order : List Nat}
    {π πinv : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
      Option (Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hπ : Frontend.orderMaps? order ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) =
      some (π, πinv))
    {fields' : Ctx ζ ℓ ι.nparams
      (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hperm : Ctx.permute? (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
      (Nat.add_assoc _ _ _) π πinv
      (((E.get η).block.ctors s c).fieldTele η ls fun p => .var p) = some fields')
    (hsurj : ∀ f : Fin (ι.ctors s c).nfields, ∃ (j : Nat)
      (hj : j < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields),
      π ⟨j, hj⟩ = some (Fin.castAdd _ f))
    {Γ : Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {τ : Subst ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) n}
    (hτ : E[Γ] ⊢ τ ⊣ (.nil : Ctx ζ ℓ 0 0) ++ ((E.get η).block.params{ls} ++ fields'))
    (hτp : ∀ (w : Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
      (hw : w.val < ι.nparams), τ w = ps ⟨w.val, hw⟩) :
    ∃ xs₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n, ∀ f, E[Γ] ⊢ xs₁ f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le)) := by
  choose jf hjf hπf using hsurj
  refine ⟨fun f => τ ⟨ι.nparams + jf f, by have := hjf f; omega⟩, fun f => ?_⟩
  have h1 := hτ ⟨ι.nparams + jf f, by have := hjf f; omega⟩
  rw [Tele.nil_append, Ctx.get_subst _ _ _ (ι.nparams + jf f) (by have := hjf f; omega) rfl,
    Ctx.entry_append_right _ _ _ (by omega) _] at h1
  obtain ⟨o, ho, hsub⟩ := permEntry_subst _ hperm (jf f) (hjf f)
    (fun w : Fin (ι.nparams + jf f) => τ (w.castLE (by have := hjf f; omega)))
  rw [hπf f] at ho
  cases ho
  rw [hsub (Fin.append ps fun previous : Fin f.val =>
    τ ⟨ι.nparams + jf (previous.castLE f.isLt.le), by
      have := hjf (previous.castLE f.isLt.le); omega⟩) ?_] at h1
  · have hent : (((E.get η).block.ctors s c).fieldTele η ls fun p => Expr.var p).entry
        (p := ι.nparams + f.val) (by omega) (by have := f.isLt; simp only []; omega) =
        (((E.get η).block.ctors s c).ordinary f).type{ls} := by
      unfold Ctor.fieldTele
      rw [Ctx.entry_append_left _ _ _ (by have := f.isLt; omega), Ctor.ordinaryFieldTele,
        Ctor.ordinaryFieldTeleAux_entry]
      have hid : Subst.liftN (fun p => Expr.var p : Subst ζ ℓ ι.nparams ι.nparams) f.val =
          Subst.id := Subst.liftN_id _
      rw [hid, Expr.subst_id]
      rfl
    exact hent ▸ h1
  · intro v w hvw
    simp only [Ctx.permuteMap?] at hvw
    split at hvw
    · rename_i hv
      cases hvw
      have e1 : v = Fin.castAdd _ ⟨v.val, hv⟩ := Fin.ext rfl
      conv_rhs => rw [e1, Fin.append_left]
      exact hτp _ hv
    · rename_i hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvw
      obtain ⟨j', hj', hw⟩ := hvw
      split at hw
      · cases hw
        have hlt : v.val - ι.nparams < f.val := by have := v.isLt; simp only [Fin.val_castAdd] at this; omega
        have e1 : v = Fin.natAdd _ ⟨v.val - ι.nparams, hlt⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [e1, Fin.append_right]
        have hinv := EraseProof.SatTyped.orderMaps?_inv hπ
          (hπf (Fin.castLE f.isLt.le ⟨v.val - ι.nparams, hlt⟩))
        have hj'' : j' = ⟨jf (Fin.castLE f.isLt.le ⟨v.val - ι.nparams, hlt⟩), hjf _⟩ := by
          have : (⟨v.val - ι.nparams, by have := f.isLt; omega⟩ :
              Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) =
              Fin.castAdd _ (Fin.castLE f.isLt.le ⟨v.val - ι.nparams, hlt⟩) := Fin.ext rfl
          rw [this, hinv] at hj'
          exact (Option.some.inj hj').symm
        subst hj''
        rfl
      · cases hw

end Middle.Feat.BrecOn
