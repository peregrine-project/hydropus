import NaturalModel.Norm.Norm2Eta
import MetaleanExt.Compat.Syntax.Structure.Projection

/-!
# Constructors in the fundamental lemma

* `ctor_rel`: at an inductive type, a constructor application whose ordinary fields are related
  at their field types (`fieldTy`) and whose recursive fields are related at the types of their
  recursive targets is related to its partner. At a proposition this is `≡`; at a block without
  structure constructor it is `IndEl.ctor` (the field relations of the type agree with the given
  ones by `TyB2.det_eq`, the recursive targets' relations by `IndEl.agree`); at a structure the
  projections of the constructor reduce to its fields (`projTerm_ctor_red`).
* `fieldTy_map_subst`: the type of an ordinary field of a constructor of a prefix, mapped into
  `E` and substituted, is `fieldTy` at the mapped head and the substituted arguments.
* `tyB2_fieldless`, `tyB2_struct_fieldless`, `tyB2_propT`: inductive types without ordinary
  fields (no field relation is needed) and propositions are reducible.

`ctorDF_valid` (`Norm2BinFund.lean`) lifts `ctor_rel` to the validity of the rule, and
`indDF_simple_valid` uses the last three for the inductive types of propositions and of blocks
without ordinary fields.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

theorem ctor_rel (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps ps₂ : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {fds fds₂ : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} {K : Nat}
    {R : Expr ζ 0 n → Expr ζ 0 n → Prop} (hT : TyB2 E K Γ (.ind η s ls ps is) R)
    (hd : E[Γ] ⊢ .ctor η s c ls ps fds recFds ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps is)
    (hf : ∀ f, ∃ K' Q, TyB2 E K' Γ (fieldTy E η s c ls ps fds f) Q ∧ Q (fds f) (fds₂ f))
    (hr : ∀ f, ∃ K' Q is', TyB2 E K' Γ (.ind η ((ι.ctors s c).recursiveTarget f) ls ps is') Q ∧
      Q (recFds f) (recFds₂ f)) :
    R (.ctor η s c ls ps fds recFds) (.ctor η s c ls ps₂ fds₂ recFds₂) := by
  rw [TyB2_eq] at hT
  cases hT with
  | prop _ hP => exact (hP _ _).2 hd
  | ne _ _ hT' he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hT'
    subst this; cases he
  | univ l' hl' _ hT' _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hT'
    cases this
  | pi PA PB _ _ hT' _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hT'
    cases this
  | ind PF hns hl _ hT' hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT'
    cases this
    -- the field relations of the type, at the identity renaming, as `TyB2`
    have hF0 : ∀ s' c' f (fds' : Fin (ι.ctors s' c').nfields → Expr ζ 0 n),
        PreRel (PF Γ Ren.id) s' c' fds' fds' f →
        TyB2 E K Γ (fieldTy E η s' c' ls ps fds' f) (PF Γ Ren.id s' c' fds' f) :=
      fun s' c' f fds' pre => by
        have := hF Γ Ren.id (TRen.id hΓ) s' c' f fds' pre
        simp only [ren_id_eq] at this
        rw [TyB2_eq]; exact this
    have key : ∀ f, PF Γ Ren.id s c fds f (fds f) (fds₂ f) ∧
        PF Γ Ren.id s c fds f (fds f) (fds f) := by
      refine fin_strong fun f ihf => ?_
      have pre : PreRel (PF Γ Ren.id) s c fds fds f := fun g hg => (ihf g hg).2
      obtain ⟨K', Q, hQ, hq⟩ := hf f
      have e := TyB2.det_eq hE (hF0 s c f fds pre) hQ hΓ
      subst e
      exact ⟨hq, (TyB2.per hE hQ hΓ).2 _ _ _ hq ((TyB2.per hE hQ hΓ).1 _ _ hq)⟩
    refine (hP _ _).2 ⟨hd, .ctor .refl .refl (fun f => (key f).2) (fun f => (key f).1)
      (fun f => ?_) ?_⟩
    · obtain ⟨K', Q, is', hQ, hq⟩ := hr f
      rw [TyB2_eq] at hQ
      exact ⟨_, TyB2U.typed hQ hq⟩
    intro f
    obtain ⟨K', Q, is', hQ, hq⟩ := hr f
    rw [TyB2_eq] at hQ
    cases hQ with
    | prop hT'' _ =>
      obtain ⟨_, _, _, _, hsort⟩ := Defeq.ind_inv hT''
      exact absurd (TypeEq.sort_inj hE hΓ hsort) (Ne.symm hl)
    | ne _ _ hT'' he _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hT''
      subst this; cases he
    | univ l' hl' _ hT'' _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hT''
      cases this
    | pi PA PB _ _ hT'' _ _ _ _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hT''
      cases this
    | struct hs' PF' _ _ _ hT'' _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT''
      cases this
      exact (hns _ _ hs').elim
    | ind PF' _ _ _ hT'' hF' _ hQ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT''
      cases this
      have e : ∀ s' c' fds' f, PreRel (PF' Γ Ren.id) s' c' fds' fds' f →
          PreRel (PF Γ Ren.id) s' c' fds' fds' f →
          ∀ t t', PF' Γ Ren.id s' c' fds' f t t' ↔ PF Γ Ren.id s' c' fds' f t t' :=
        fun s' c' fds' f h1 h2 => by
          have h1' := hF' Γ Ren.id (TRen.id hΓ) s' c' f fds' h1
          simp only [ren_id_eq] at h1'
          rw [← TyB2_eq] at h1'
          exact TyB2.det hE h1' (hF0 s' c' f fds' h2) hΓ
      exact IndEl.agree e ((hQ _ _).1 hq).2
  | struct hs PF hps hl _ hT' hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hT'
    cases this
    have hc := hs.ctor_unique c
    subst hc
    have his : is = hs.indices := hs.indices_eq is
    subst his
    have hr1 : recFds = hs.recursive := funext fun f => (hs.no_recursive.false f).elim
    have hr2 : recFds₂ = hs.recursive := funext fun f => (hs.no_recursive.false f).elim
    subst hr1 hr2
    have hF0 : ∀ f (fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n),
        PreRel (PF Γ Ren.id) s c fds' fds' f →
        TyB2 E K Γ (fieldTy E η s c ls ps fds' f) (PF Γ Ren.id s c fds' f) :=
      fun f fds' pre => by
        have := hF Γ Ren.id (TRen.id hΓ) f fds' pre
        simp only [ren_id_eq] at this
        rw [TyB2_eq]; exact this
    have e := hresp Γ Ren.id (TRen.id hΓ)
    have hred₁ : ∀ f, E ⊢ hs.projTerm η ls ps f (.ctor η s c ls ps fds hs.recursive) ⤳ₓ* fds f :=
      fun f => projTerm_ctor_red hs fds f
    have hred₂ : ∀ f, E ⊢ hs.projTerm η ls ps f (.ctor η s c ls ps₂ fds₂ hs.recursive) ⤳ₓ*
        fds₂ f := fun f => projTerm_ctor_red hs fds₂ f
    have hty₁ := proj_facts hE hΓ hs hps hd.left
    have hty₂ : ∀ f, E[Γ] ⊢ hs.projTerm η ls ps f (.ctor η s c ls ps₂ fds₂ hs.recursive) :
        fieldTy E η s c ls ps
          (fun g => hs.projTerm η ls ps g (.ctor η s c ls ps fds hs.recursive)) f := fun f => by
      have := (hs.projTerm_congr (hE.entryWF η).block f (fun p => hps p) hd).right
      rwa [Inductive.IsStructure.projType_eq_projTypeWith] at this
    have key : ∀ f,
        PF Γ Ren.id s c fds f (fds f) (fds f) ∧
        PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g (.ctor η s c ls ps fds hs.recursive)) f
          (hs.projTerm η ls ps f (.ctor η s c ls ps fds hs.recursive)) (fds f) ∧
        PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g (.ctor η s c ls ps fds hs.recursive)) f
          (hs.projTerm η ls ps f (.ctor η s c ls ps fds hs.recursive))
          (hs.projTerm η ls ps f (.ctor η s c ls ps₂ fds₂ hs.recursive)) ∧
        PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g (.ctor η s c ls ps fds hs.recursive)) f
          (hs.projTerm η ls ps f (.ctor η s c ls ps fds hs.recursive))
          (hs.projTerm η ls ps f (.ctor η s c ls ps fds hs.recursive)) := by
      refine fin_strong fun f ihf => ?_
      have preF : PreRel (PF Γ Ren.id) s c fds fds f := fun g hg => (ihf g hg).1
      have preP : PreRel (PF Γ Ren.id) s c _ _ f := fun g hg => (ihf g hg).2.2.2
      have prePF : PreRel (PF Γ Ren.id) s c
          (fun g => hs.projTerm η ls ps g (.ctor η s c ls ps fds hs.recursive)) fds f :=
        fun g hg => (ihf g hg).2.1
      obtain ⟨K', Q, hQ, hq⟩ := hf f
      have eq := TyB2.det_eq hE (hF0 f fds preF) hQ hΓ
      subst eq
      have hT := hF0 f _ preP
      have a1 := (e f _ _ prePF _ _).2 hq
      have a2 := (e f _ _ prePF _ _).2 ((TyB2.per hE hQ hΓ).2 _ _ _ hq ((TyB2.per hE hQ hΓ).1 _ _ hq))
      have c1 := TyB2.head hE hT hΓ (hred₁ f) (hty₁ f) a2
      have d1 := TyB2.head hE hT hΓ (hred₁ f) (hty₁ f) a1
      have d2 := TyB2.head hE hT hΓ (hred₂ f) (hty₂ f) ((TyB2.per hE hT hΓ).1 _ _ d1)
      exact ⟨(TyB2.per hE hQ hΓ).2 _ _ _ hq ((TyB2.per hE hQ hΓ).1 _ _ hq), c1, (TyB2.per hE hT hΓ).1 _ _ d2,
        (TyB2.per hE hT hΓ).2 _ _ _ c1 ((TyB2.per hE hT hΓ).1 _ _ c1)⟩
    exact (hP _ _).2 ⟨hd, fun f => (key f).2.2.2, fun f => (key f).2.2.1⟩

/-- The type of an ordinary field that is a parameter. -/
theorem fieldTy_param {E : Env ζ} {m : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 m} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 m}
    {f : Fin (ι.ctors s c).nfields} {q : Fin ι.nparams}
    (h : (((E.get η).block.ctors s c).ordinary f).type = .var (Fin.castAdd f.val q)) :
    fieldTy E η s c ls ps fds f = ps q := by
  simp only [fieldTy, h]
  simp [Expr.subst]

/-! ## Inductive types without ordinary fields, propositions -/

/-- **Blocks without ordinary fields.** -/
theorem tyB2_fieldless {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} (Γ : Ctx ζ 0 0 n) (K : Nat)
    (hnf : ∀ s c, (ι.ctors s c).nfields = 0) (hns : ∀ s c, ¬ (E.get η).block.IsStructure s c)
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (hT : E[Γ] ⊢ .ind η s ls ps is : .sort (E.get η).block.level{ls}) :
    TyB2 E K Γ (.ind η s ls ps is) fun t t' => E[Γ] ⊢ t ≡ t' : .ind η s ls ps is ∧
      IndEl E Γ η ls (fun _ _ _ _ _ _ => False) s t t' := by
  rw [TyB2_eq]
  exact .ind (fun _ _ _ _ _ _ _ _ => False) hns hl hT .refl
    (fun _ _ _ s c f _ _ => (Fin.cast (hnf s c) f).elim0)
    (fun _ _ _ s c f _ _ _ => (Fin.cast (hnf s c) f).elim0) fun _ _ => Iff.rfl

/-- A structure type without ordinary fields is reducible: its elements are the `≡` ones. -/
theorem tyB2_struct_fieldless {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n} (Γ : Ctx ζ 0 0 n)
    (K : Nat) (hs : (E.get η).block.IsStructure s c) (hnf : (ι.ctors s c).nfields = 0)
    (hl : (E.get η).block.level{ls} ≠ .zero)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ] ⊢ .ind η s ls ps is : .sort (E.get η).block.level{ls}) :
    TyB2 E K Γ (.ind η s ls ps is) fun t t' => E[Γ] ⊢ t ≡ t' : .ind η s ls ps is := by
  rw [TyB2_eq]
  refine .struct hs (fun _ _ _ _ _ _ _ _ => False) hps hl hT .refl
    (fun _ _ _ f _ _ => (Fin.cast hnf f).elim0) (fun _ _ _ f _ _ _ => (Fin.cast hnf f).elim0)
    fun t t' => ⟨fun h => ⟨h, fun f => (Fin.cast hnf f).elim0, fun f => (Fin.cast hnf f).elim0⟩,
      fun h => h.1⟩

/-- A proposition is reducible: its elements are the `≡` ones. -/
theorem tyB2_propT {n : Nat} {Γ : Ctx ζ 0 0 n} {K : Nat} {T : Expr ζ 0 n}
    (hT : E[Γ] ⊢ T : .prop) : TyB2 E K Γ T fun t t' => E[Γ] ⊢ t ≡ t' : T := by
  rw [TyB2_eq]; exact .prop hT fun _ _ => Iff.rfl


section
variable {ζ₀ : Sigs}

/-- The type of an ordinary field of a constructor of a prefix, mapped into `E` and
substituted. -/
theorem fieldTy_map_subst {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as) {n m : Nat} {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ₀ 0 n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₀ 0 n) (f : Fin (ι.ctors s c).nfields)
    (σ : Subst ζ 0 n m) :
    (((((E₀.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))).map
          p.sigs).subst σ =
      fieldTy E (η.map p.sigs) s c ls (fun q => ((ps q).map p.sigs).subst σ)
        (fun g => ((fds g).map p.sigs).subst σ) f := by
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  simp only [fieldTy, hblk]
  simp [Inductive.map, Ctor.map, Field.map, Expr.subst_subst]

end

end NaturalModel.Norm
