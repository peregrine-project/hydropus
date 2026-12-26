import NaturalModel.Struct3.SK.OracleRunX
import NaturalModel.Struct3.SK.GenPropMut

/-!
# Propositional axioms in the tower model: `propext` and `Quot.sound`

The tower model has levels in its codes, and the erasure realises every proof by `□`
(`real_pf`). An axiom whose type is a proposition at every level assignment therefore has a
certificate (`headOC_propAx`), with no condition on the head value. Its semantic validity is
Metalean's: `propext_valid` and `quotSound_valid` make the value `none` a member of the
denotation of the type in every model whose interpretation of `Eq` and `Iff` is classical
(`models_snoc_propext`, `models_snoc_quotSound`), hence `HeadSound` of the extension.

* `EpSnoc Ep t r`: the erasure of `E.snoc entry`, `Ep` on the old heads, `t` for a new constant,
  `r` for the recursor of a new block;
* `headOC_propAx`, `headOCc_propAx`: certificates of an axiom whose type is a proposition;
* `headOC_snoc_propAx`, `headOCc_snoc_propAx`: certificates of every head of `E.snoc (.axiom T)`
  from those of `E`;
* `propextType_prop`, `quotSoundType_prop`: the types of `propext` and `Quot.sound` are
  propositions;
* `models_snoc_propext`, `models_snoc_quotSound`, `headSound_snoc_propext`,
  `headSound_snoc_quotSound`;
* `vdecide_structX_propext`, `vdecide_structX_quotSound`: `vdecide_structX_oracle` for
  `E.snoc (.axiom propextType)` and `E.snoc (.axiom quotSoundType)`, every hypothesis on the axiom
  discharged. Entries after the axiom keep its certificate (`headOCc_there`).

`Classical.choice` is not covered: its type `∀ α : Sort u, Nonempty α → α` is not a proposition
at `u ≥ 1` (`choiceType_not_prop`), so `headOC_propAx` does not apply, and `no_choice_realizer_struct` shows that no λ□ term
realises it at two types with disjoint realizers. It stays excluded in relevant positions: a
program may contain it only where the oracle erases it (`Uses` with `A.const` false at its head).
-/

namespace NaturalModel.Struct3.PropAx

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3 (InFrag)
open NaturalModel.Struct3 (HeadOC OCAt OCConst ErExtendsP headOC_there openCasesX_of_headOC real_pf
  FT Real)
open NaturalModel.Struct3.SK.GP (HeadOCc headOCc_there openCasesX_of_headOCc headOCc_of_headOC)

universe u

/-! ## The erasure of an appended entry -/

/-- The erasure of `E.snoc entry`: `Ep` on the heads of `E`, `t` for a new constant, `□` for the
constructors and `r` for the recursor of a new block. -/
def EpSnoc {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (t : LBTerm)
    (r : Nat → List LBTerm → LBTerm → LBTerm := fun _ _ _ => .box) : ErParams (ζ.snoc sig) where
  cst η := match η.unstep with
    | some η' => Ep.cst η'
    | none => t
  ctor η s c args := match η.unstep with
    | some η' => Ep.ctor η' s c args
    | none => .box
  recr η s xs m := match η.unstep with
    | some η' => Ep.recr η' s xs m
    | none => r s xs m

theorem erExtendsP_EpSnoc {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (t : LBTerm)
    (r : Nat → List LBTerm → LBTerm → LBTerm := fun _ _ _ => .box) :
    ErExtendsP (Sigs.Prefix.step .refl) Ep (EpSnoc (sig := sig) Ep t r) :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem EpSnoc_closed {ζ : Sigs} {sig : Sig} {Ep : ErParams ζ} (h₀ : Ep.Closed) {t : LBTerm}
    (ht : closedn 0 t = true) {r : Nat → List LBTerm → LBTerm → LBTerm}
    (hr : ∀ s k ms m, (∀ a ∈ ms, closedn k a = true) → closedn k m = true →
      closedn k (r s ms m) = true) : (EpSnoc (sig := sig) Ep t r).Closed where
  cst η := by
    cases η with
    | here => exact ht
    | there η => exact h₀.cst η
  ctor η s c args n h := by
    cases η with
    | here => rfl
    | there η => exact h₀.ctor η s c args n h
  recr η s k ms m h₁ h₂ := by
    cases η with
    | here => exact hr s k ms m h₁ h₂
    | there η => exact h₀.recr η s k ms m h₁ h₂

/-! ## The certificate of a propositional axiom -/

section cert

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- The type of a constant, read in an extension, is a proposition in every context. -/
theorem constType_prop_map {ζ : Sigs} {E : Env ζ} {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)}
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (E.get η).constType{ls} : .sort l)
    {ζ' : Sigs} {E' : Env ζ'} (pre : E.as ⟶ E'.as) {n : Nat} (Γ : Ctx ζ' 0 0 n)
    (ls : Fin nl → Level 0) : ∃ l : Level 0, l.eval ν0 = 0 ∧
      E'[Γ] ⊢ (E'.get (η.map pre.sigs)).constType{ls}.wkClosed : .sort l := by
  obtain ⟨l, hl, h0⟩ := hprop ls
  have h := Defeq.map pre h0
  refine ⟨l, hl, ?_⟩
  rw [Env.get_map pre η, Entry.constType_map', ← Expr.map_instL]
  have h' : E'[.nil] ⊢ ((E.get η).constType{ls}).map pre.sigs : .sort l := h
  simpa using Defeq.wkClosed (Γ := Γ) h'

/-- **The certificate of an axiom whose type is a proposition** at every level assignment: in
every extension, the constant is a proof, realised by `□` (`real_pf` at `canonPf`). -/
theorem headOC_propAx {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} (hk : kind ≠ .def)
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (E.get η).constType{ls} : .sort l) :
    HeadOC S E H Ep η := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  refine ⟨fun {n Γ ls l} ht _ hΓ => ?_, fun h => absurd h hk⟩
  have hd : E'[Γ] ⊢ .const (η.map pre.sigs) ls : (E'.get (η.map pre.sigs)).constType{ls}.wkClosed :=
    .constDF ht
  obtain ⟨l0, hl0, h0⟩ := constType_prop_map hprop pre Γ ls
  have hp : canonPf E' Γ (.const (η.map pre.sigs) ls) = true :=
    ((canonPf_ok hE') Γ _ _ l0 hΓ hd h0).2 hl0
  have R := real_pf (S := S) (Ep := Ep') hE' HS' (canonPf_ok hE') hΓ hd hp
  exact ⟨fun _ => R, fun _ => R⟩

theorem headOCc_propAx {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} (hk : kind ≠ .def)
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (E.get η).constType{ls} : .sort l) :
    HeadOCc S E H Ep η :=
  headOCc_of_headOC (headOC_propAx S hk hprop)

/-- **The certificates of every head of `E.snoc (.axiom T)`** from those of `E`, when `T` is a
proposition at every level assignment. The head value of the axiom is arbitrary. -/
theorem headOC_snoc_propAx {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {nl : Nat}
    {T : Expr ζ nl 0} (v : SigSem M (.const .axiom nl)) (t : LBTerm)
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧ (E.snoc (.axiom T))[.nil] ⊢
      ((E.snoc (.axiom T)).get (Head.here : Head (ζ.snoc (.const .axiom nl)) _)).constType{ls} :
        .sort l)
    (h : ∀ {sig : Sig} (θ : Head ζ sig), HeadOC S E H Ep θ) :
    ∀ {sig : Sig} (θ : Head (ζ.snoc (.const .axiom nl)) sig),
      HeadOC S (E.snoc (.axiom T)) (H.snoc v) (EpSnoc Ep t) θ
  | _, .here => headOC_propAx S (by decide) hprop
  | _, .there θ => headOC_there S (H.extends_snoc v) (erExtendsP_EpSnoc Ep t) (h θ)

theorem headOCc_snoc_propAx {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {nl : Nat}
    {T : Expr ζ nl 0} (v : SigSem M (.const .axiom nl)) (t : LBTerm)
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧ (E.snoc (.axiom T))[.nil] ⊢
      ((E.snoc (.axiom T)).get (Head.here : Head (ζ.snoc (.const .axiom nl)) _)).constType{ls} :
        .sort l)
    (h : ∀ {sig : Sig} (θ : Head ζ sig), HeadOCc S E H Ep θ) :
    ∀ {sig : Sig} (θ : Head (ζ.snoc (.const .axiom nl)) sig),
      HeadOCc S (E.snoc (.axiom T)) (H.snoc v) (EpSnoc Ep t) θ
  | _, .here => headOCc_propAx S (by decide) hprop
  | _, .there θ => headOCc_there (H.extends_snoc v) (erExtendsP_EpSnoc Ep t) (h θ)

end cert

/-! ## The types of `propext` and `Quot.sound` are propositions -/

section types

variable {ζ : Sigs} {E : Env ζ}

/-- The type of an appended axiom, read in the extended environment. -/
theorem hprop_snoc {nl : Nat} {T : Expr ζ nl 0}
    (hT : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧ E[.nil] ⊢ T{ls} : .sort l) :
    ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧ (E.snoc (.axiom T))[.nil] ⊢
      ((E.snoc (.axiom T)).get (Head.here : Head (ζ.snoc (.const .axiom nl)) _)).constType{ls} :
        .sort l := by
  intro ls
  obtain ⟨l, hl, h⟩ := hT ls
  refine ⟨l, hl, ?_⟩
  have h' := Defeq.map (Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc (.axiom T))) h
  change (E.snoc (.axiom T))[.nil] ⊢ ((Entry.axiom T).map stepP).constType{ls} : .sort l
  rw [Entry.constType_map', ← Expr.map_instL]
  exact h'

/-- **The type of `propext` is a proposition.** -/
theorem propextType_prop {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block) :
    ∀ ls : Fin 0 → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (propextType ηeq ηiff){ls} : .sort l := by
  intro ls
  rw [show (propextType ηeq ηiff){ls} = propextType ηeq ηiff from by
    rw [show ls = (fun p : Fin 0 => (Level.param p : Level 0)) from funext fun i => i.elim0]
    exact Expr.instL_param _]
  let Γ₁ : Ctx ζ 0 0 2 := #t[.prop, .prop]
  have hi : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] : .prop := by
    suffices h : E[Γ₁] ⊢ .ind ηiff 0 ![] ![#0, #1] ![] :
        .sort (E.get ηiff).block.level{(![] : Fin 0 → Level 0)} by
      simpa [hiff, Iff.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [hiff]
        exact .var .sortDF
      · rw [hiff]
        exact .var .sortDF
    · exact fun i => Fin.elim0 i
  let Γ₂ := Γ₁.snoc (.ind ηiff 0 ![] ![#0, #1] ![])
  have he : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] : .prop := by
    suffices h : E[Γ₂] ⊢ .ind ηeq 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] :
        .sort (E.get ηeq).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
      simpa [heq, Eq.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [heq]
        exact .sortDF
      · rw [heq]
        exact .var .sortDF
    · intro i
      fin_cases i
      rw [heq]
      exact .var .sortDF
  refine ⟨_, ?_, .forallEDF .sortDF
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))⟩
  rfl

/-- **The type of `Quot.sound` is a proposition** at every universe argument. -/
theorem quotSoundType_prop {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block) :
    ∀ ls : Fin 1 → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (quotSoundType ηeq ηquot){ls} : .sort l := by
  let l : Level 1 := .param ⟨0, by decide⟩
  let Γ₁ : Ctx ζ 1 0 4 := #t[.sort l, Quot.relType #0, #0, #0]
  have hα₁ : E[Γ₁] ⊢ #0 : .sort l := .var .sortDF
  have hr₁ : E[Γ₁] ⊢ #1 : Quot.relType #0 :=
    .var (Quot.relType_congr hα₁)
  have ha₁ : E[Γ₁] ⊢ #2 : #0 := .var hα₁
  have hb₁ : E[Γ₁] ⊢ #3 : #0 := .var hα₁
  have hcod : E[Γ₁.snoc #0] ⊢ .forallE #0 .prop : .sort (.imax l .one) :=
    .forallEDF (.var .sortDF) .sortDF .sortDF
  have hrel : E[Γ₁] ⊢ (.appList #1 (List.cons #2 (List.cons #3 List.nil))) : .prop :=
    .appDF (t' := .prop) hα₁ .sortDF
      (by
        simpa [Expr.inst, Subst.extend, Subst.id] using
          Defeq.appDF hα₁ hcod hr₁ ha₁ (hcod.inst_congr ha₁))
      hb₁ .sortDF
  let Γ₂ := Γ₁.snoc (.appList #1 (List.cons #2 (List.cons #3 List.nil)))
  have hα₂ : E[Γ₂] ⊢ #0 : .sort l := .var .sortDF
  have hr₂ : E[Γ₂] ⊢ #1 : Quot.relType #0 :=
    .var (Quot.relType_congr hα₂)
  have ha₂ : E[Γ₂] ⊢ #2 : #0 := .var hα₂
  have hb₂ : E[Γ₂] ⊢ #3 : #0 := .var hα₂
  have htype := Quot.eqApp_congr heq
    (Defeq.quotDF (η := ηquot) hα₂ hr₂)
    (.quotMkDF hα₂ hr₂ ha₂) (.quotMkDF hα₂ hr₂ hb₂)
  have h₄ := Defeq.forallEDF hrel htype htype
  have h₃ := Defeq.forallEDF (.var .sortDF) h₄ h₄
  have h₂ := Defeq.forallEDF (.var .sortDF) h₃ h₃
  have h₁ := Defeq.forallEDF (Quot.relType_congr (.var .sortDF)) h₂ h₂
  have h₀ : E[.nil] ⊢ quotSoundType ηeq ηquot : _ := Defeq.forallEDF .sortDF h₁ h₁
  intro ls
  refine ⟨_, ?_, h₀.instLevel ls⟩
  erw [Level.eval_inst]
  simp [Nat.imax]

/-- **The type of `Classical.choice` is no proposition at a positive universe**: `headOC_propAx`
does not apply to it there (at `Sort 0` it is a proposition and is erased). -/
theorem choiceType_not_prop (hE : EnvWF E) {η : Head ζ (.inductive Nonempty.sig)}
    (hne : (E.get η).block = Nonempty.block) (ls : Fin 1 → Level 0) (hu : (ls 0).eval ν0 ≠ 0) :
    ¬ ∃ l : Level 0, l.eval ν0 = 0 ∧ E[.nil] ⊢ (classicalChoiceType η){ls} : .sort l := by
  rintro ⟨l, hl, h⟩
  let L : Level 1 := .param ⟨0, by decide⟩
  have hn : E[#t[.sort L]] ⊢ .ind η 0 (fun _ => L) ![#0] ![] : .prop := by
    suffices h : E[#t[.sort L]] ⊢ .ind η 0 (fun _ => L) ![#0] ![] :
        .sort (E.get η).block.level{fun _ : Fin 1 => L} by
      simpa [hne, Nonempty.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      rw [hne]
      exact .var .sortDF
    · exact fun i => Fin.elim0 i
  have h0 : E[.nil] ⊢ classicalChoiceType η : _ := .forallEDF .sortDF
    (.forallEDF hn (.var .sortDF) (.var .sortDF))
    (.forallEDF hn (.var .sortDF) (.var .sortDF))
  have e := TypeEq.sort_inj hE .nil (Defeq.uniqTy hE .nil h (h0.instLevel ls))
  have e' := congrArg (Level.eval ν0) e
  rw [hl] at e'
  erw [Level.eval_inst] at e'
  simp [Nat.imax] at e'
  have e'' := e' hu
  rw [if_neg hu] at e''
  have h2 : Level.eval ν0 (ls 0) + 1 ≤ (Level.eval ν0 (ls 0) + 1).max (Level.eval ν0 (ls 0)) := by
    exact Nat.le_max_left _ _
  rw [← e''] at h2
  omega

end types

/-! ## Models of the extension -/

section models

variable {M : StructModel.{u}} {Q : QuotModel M} {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ}
  {H : HeadSem ζ M}

/-- **A model of `E` extends to `E.snoc propext`**, the axiom with the value `none`, when the
interpretation of blocks is classical (`Iff` is equivalence). -/
theorem models_snoc_propext (CI : ClassicalInterp Ind) (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block) :
    Models Q Ind (E.snoc (.axiom (propextType ηeq ηiff)))
      (H.snoc (sig := .const .axiom 0) fun _ => none) :=
  hM.val (entry := .axiom (propextType ηeq ηiff)) (fun _ => none) (by decide) fun us =>
    (propext_valid hE heq hiff (Ind.eqValid _ hE ((hM.ok hE).ind _) heq)
      (CI.iffValid _ hE ((hM.ok hE).ind _) hiff) us).mem_none

/-- **A model of `E` extends to `E.snoc Quot.sound`**, the axiom with the value `none`. -/
theorem models_snoc_quotSound (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block) :
    Models Q Ind (E.snoc (.axiom (quotSoundType ηeq ηquot)))
      (H.snoc (sig := .const .axiom 1) fun _ => none) :=
  hM.val (entry := .axiom (quotSoundType ηeq ηquot)) (fun _ => none) (by decide) fun us =>
    (quotSound_valid hE heq ((hM.ok hE).quot _) (Ind.eqValid _ hE ((hM.ok hE).ind _) heq)
      us).mem_none

/-- **`HeadSound` of `E.snoc propext`.** -/
theorem headSound_snoc_propext (CI : ClassicalInterp Ind) (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block)
    (hE' : EnvWF (E.snoc (.axiom (propextType ηeq ηiff)))) {ℓ : Nat} (ν : Param ℓ → Nat) :
    HeadSound (E.snoc (.axiom (propextType ηeq ηiff))) M
      (H.snoc (sig := .const .axiom 0) fun _ => none) ν :=
  headSound_of_ok hE' ((models_snoc_propext CI hM hE heq hiff).ok hE') ν

/-- **`HeadSound` of `E.snoc Quot.sound`.** -/
theorem headSound_snoc_quotSound (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block)
    (hE' : EnvWF (E.snoc (.axiom (quotSoundType ηeq ηquot)))) {ℓ : Nat} (ν : Param ℓ → Nat) :
    HeadSound (E.snoc (.axiom (quotSoundType ηeq ηquot))) M
      (H.snoc (sig := .const .axiom 1) fun _ => none) ν :=
  headSound_of_ok hE' ((models_snoc_quotSound hM hE heq).ok hE') ν

end models

/-! ## The meta-theorem for environments that end with `propext` -/

section vd

variable {M : StructModel.{u}} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)}
  {Q : QuotModel M} {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M}
  {Ep : ErParams ζ}

/-- **`vdecide_structX_oracle` for `E.snoc propext`.** The hypotheses on `E`: a model `hM` with a
classical interpretation of blocks, certificates of all heads (`hOC`, under closedness), a closed
erasure; the axiom needs nothing more (its certificate is `headOC_propAx`, its validity
`propext_valid`). The hypotheses on the program are those of `vdecide_structX_oracle`. -/
theorem vdecide_structX_propext (CI : ClassicalInterp Ind) (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}
    (heq : (E.get ηeq).block = Eq.block) (hiff : (E.get ηiff).block = Iff.block)
    (hc : Ep.Closed) (hOC : ∀ {sig : Sig} (θ : Head ζ sig), HeadOCc S E H Ep θ)
    (A : Allow (ζ.snoc (.const .axiom 0))) {pf : ProofOracle (ζ.snoc (.const .axiom 0))}
    (hpf : OracleOK (E.snoc (.axiom (propextType ηeq ηiff))) pf)
    {t tB ttrue : Expr (ζ.snoc (.const .axiom 0)) 0 0}
    (hty : (E.snoc (.axiom (propextType ηeq ηiff)))[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den (E.snoc (.axiom (propextType ηeq ηiff))) M
      (H.snoc (sig := .const .axiom 0) fun _ => none) ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den (E.snoc (.axiom (propextType ηeq ηiff))) M
        (H.snoc (sig := .const .axiom 0) fun _ => none) ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS (EpSnoc Ep .box) pf Ctx.nil t) vtrue) :
    den (E.snoc (.axiom (propextType ηeq ηiff))) M (H.snoc (sig := .const .axiom 0) fun _ => none)
        ν0 Ctx.nil t Fin.elim0 =
      den (E.snoc (.axiom (propextType ηeq ηiff))) M
        (H.snoc (sig := .const .axiom 0) fun _ => none) ν0 Ctx.nil ttrue Fin.elim0 := by
  have hE' : EnvWF (E.snoc (.axiom (propextType ηeq ηiff))) :=
    .snoc hE (.axiom (propextType_isType heq hiff))
  have HS := headSound_snoc_propext CI hM hE heq hiff hE' ν0
  have hc' : (EpSnoc (sig := .const .axiom 0) Ep .box).Closed := EpSnoc_closed hc rfl (fun _ _ _ _ _ _ => rfl)
  have OC := openCasesX_of_headOCc hE' HS hc'
    (headOCc_snoc_propAx S (fun _ => none) .box (hprop_snoc (propextType_prop heq hiff)) hOC) A
  exact NaturalModel.Struct3.SK.GP.vdecide_structX_oracle hE' HS hpf hc' OC hty hfr hu hfo hev

/-- **`vdecide_structX_oracle` for `E.snoc Quot.sound`**, as `vdecide_structX_propext`; the axiom's
certificate is `headOC_propAx` (`quotSoundType_prop`), its validity `quotSound_valid`. -/
theorem vdecide_structX_quotSound (hM : Models Q Ind E H) (hE : EnvWF E)
    {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}
    (heq : (E.get ηeq).block = Eq.block)
    (hc : Ep.Closed) (hOC : ∀ {sig : Sig} (θ : Head ζ sig), HeadOCc S E H Ep θ)
    (A : Allow (ζ.snoc (.const .axiom 1))) {pf : ProofOracle (ζ.snoc (.const .axiom 1))}
    (hpf : OracleOK (E.snoc (.axiom (quotSoundType ηeq ηquot))) pf)
    {t tB ttrue : Expr (ζ.snoc (.const .axiom 1)) 0 0}
    (hty : (E.snoc (.axiom (quotSoundType ηeq ηquot)))[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses pf A Ctx.nil t) {vtrue : LBTerm}
    (hfo : ∀ o, S.RelO (M.decode (den (E.snoc (.axiom (quotSoundType ηeq ηquot))) M
      (H.snoc (sig := .const .axiom 1) fun _ => none) ν0 Ctx.nil tB Fin.elim0)) o vtrue →
      o = den (E.snoc (.axiom (quotSoundType ηeq ηquot))) M
        (H.snoc (sig := .const .axiom 1) fun _ => none) ν0 Ctx.nil ttrue Fin.elim0)
    (hev : Ev ρ (erS (EpSnoc Ep .box) pf Ctx.nil t) vtrue) :
    den (E.snoc (.axiom (quotSoundType ηeq ηquot))) M
        (H.snoc (sig := .const .axiom 1) fun _ => none) ν0 Ctx.nil t Fin.elim0 =
      den (E.snoc (.axiom (quotSoundType ηeq ηquot))) M
        (H.snoc (sig := .const .axiom 1) fun _ => none) ν0 Ctx.nil ttrue Fin.elim0 := by
  have hE' : EnvWF (E.snoc (.axiom (quotSoundType ηeq ηquot))) :=
    .snoc hE (.axiom (quotSoundType_isType heq))
  have HS := headSound_snoc_quotSound hM hE heq hE' ν0
  have hc' : (EpSnoc (sig := .const .axiom 1) Ep .box).Closed :=
    EpSnoc_closed hc rfl (fun _ _ _ _ _ _ => rfl)
  have OC := openCasesX_of_headOCc hE' HS hc'
    (headOCc_snoc_propAx S (fun _ => none) .box (hprop_snoc (quotSoundType_prop heq)) hOC) A
  exact NaturalModel.Struct3.SK.GP.vdecide_structX_oracle hE' HS hpf hc' OC hty hfr hu hfo hev

end vd

end NaturalModel.Struct3.PropAx
