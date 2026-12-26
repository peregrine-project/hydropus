import NaturalModel.Norm.Norm2BinFund
import NaturalModel.Norm.Norm2CoRed

/-!
# `indDF` from the relation of the field types

`indDF_fieldTyRel_valid`: the inductive type of a block of level other than `0` without structure
constructor is valid at its sort, if the block's field types are related at related parameters
and related earlier fields (`FieldTyRel`). The field relation of field `f` at the earlier fields
`fds` is the relation of `fieldTy … fds f` at the left parameters; `FieldTyRel` gives it at the
right parameters too (the second premise of `TyB2U.ind`) and shows that related earlier fields
give the same relation (the respect premise). `indDF_param_valid` is the case where the field
types are parameters, where this relation is the parameter's.

`FieldTyRel` (`Norm2BinFund.lean`, the open field `IndRulesValid.fieldTyRel`) is a statement about
the block's own field types: it follows from the fundamental
lemma applied to the field types in the block's context, in the prefix of the environment before
the block.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

/-- **Validity of `indDF` from the relation of the field types** (a block of level other than `0`
without structure constructor). -/
theorem indDF_fieldTyRel_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hlev : (E₀.get η).block.level{ls} ≠ .zero)
    (hns : ∀ s c, ¬ (E₀.get η).block.IsStructure s c)
    (hFR : FieldTyRel E (η.map p.sigs) ls)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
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
  have hns' : ∀ s c, ¬ (E.get (η.map p.sigs)).block.IsStructure s c := by
    intro s c h
    rw [hblk] at h
    exact hns s c ⟨h.sort_unique, h.ctor_unique, h.no_indices, h.no_recursive,
      (Inductive.largeElim_map _ _).mp h.largeElim⟩
  have hl' : (E.get (η.map p.sigs)).block.level{ls} ≠ .zero := by rw [hlevm]; exact hlev
  -- the parameters, related at every typed renaming
  have hPR : ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren m k'), TRen E Θ' Δ ρ' →
      ParRelL E (E.get (η.map p.sigs)).block ls Θ'
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (fun q => Norm.ren ρ' (((ps₂ q).map p.sigs).subst σ')) ∧
        ParRelL E (E.get (η.map p.sigs)).block ls Θ'
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ)) := by
    intro k' Θ' ρ' hρ'
    have key : ∀ q, ∃ (K : Nat) (P : Expr ζ 0 k' → Expr ζ 0 k' → Prop),
        TyB2 E K Θ' ((E.get (η.map p.sigs)).block.paramType ls
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ)) q) P ∧
        P (Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (Norm.ren ρ' (((ps₂ q).map p.sigs).subst σ')) := by
      intro q
      obtain ⟨K, P, h1, _, h3⟩ := ihps q Δ σ σ' hs
      obtain ⟨P', g1, g2⟩ := TyB2.mono hE h1 hs.1 hρ'
      refine ⟨K, P', ?_, g2 _ _ h3⟩
      rw [hblk]
      simpa only [Norm.ren, Inductive.paramType_subst, Inductive.paramType_map] using g1
    refine ⟨key, fun q => ?_⟩
    obtain ⟨K, P, h1, h2⟩ := key q
    exact ⟨K, P, h1, TyB2.trans hE h1 hρ'.wf h2 (TyB2.symm hE h1 hρ'.wf h2)⟩
  simp only [Expr.map, Expr.subst]
  rw [← hlevm]
  refine ⟨_, _, tyB2_sort _ (Nat.lt_succ_self _), tyB2_sort _ (Nat.lt_succ_self _), D, ?_,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h) (fun h => by cases h)⟩
  intro k Θ ρ hρ
  have Dρ := hρ.defeq D
  simp only [ren, Expr.subst] at Dρ ⊢
  have hconv := TypeEq.ofDefEq Dρ
  -- the field relations: those of the field types at the left parameters
  let PF : KFRel ζ ι k := fun {k'} Θ' ρ' s c fds f t t' => ∃ (K : Nat)
    (P : Expr ζ 0 k' → Expr ζ 0 k' → Prop), TyB2 E K Θ'
      (fieldTy E (η.map p.sigs) s c ls
        (fun q => Norm.ren (Ren.comp ρ' ρ) (((ps₁ q).map p.sigs).subst σ)) fds f) P ∧ P t t'
  have hF : ∀ (ps : Fin ι.nparams → Expr ζ 0 m) (j : Bool),
      (ps = if j then (fun q => ((ps₁ q).map p.sigs).subst σ)
        else (fun q => ((ps₂ q).map p.sigs).subst σ')) →
      ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' →
        ∀ s c f (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 k'), PreRel (PF Θ' ρ') s c fds fds f →
          TyB2U E (lev (E.get (η.map p.sigs)).block.level{ls})
            (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Θ'
            (fieldTy E (η.map p.sigs) s c ls (fun q => Norm.ren ρ' (Norm.ren ρ (ps q))) fds f)
            (PF Θ' ρ' s c fds f) := by
    intro ps j hps k' Θ' ρ' hρ' s c f fds hpre
    have hc : (fun q => Norm.ren ρ' (Norm.ren ρ (ps q))) =
        fun q => Norm.ren (Ren.comp ρ' ρ) (ps q) := funext fun q => ren_ren _ _ _
    rw [hc, ← TyB2_eq]
    obtain ⟨hPR1, hPR2⟩ := hPR Θ' (Ren.comp ρ' ρ) (hρ'.comp hρ)
    cases j with
    | true =>
      subst hps
      obtain ⟨P, h1, _⟩ := hFR Θ' _ _ hρ'.wf hPR2 s c f fds fds hpre
      exact TyB2.congr h1 fun t t' => ⟨fun h => ⟨_, P, h1, h⟩,
        fun ⟨_, P', h', hP'⟩ => (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
    | false =>
      subst hps
      obtain ⟨P, h1, h2⟩ := hFR Θ' _ _ hρ'.wf hPR1 s c f fds fds hpre
      exact TyB2.congr h2 fun t t' => ⟨fun h => ⟨_, P, h1, h⟩,
        fun ⟨_, P', h', hP'⟩ => (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
  have hresp : ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' →
      ∀ s c f (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 k'),
        PreRel (PF Θ' ρ') s c fds fds' f →
        ∀ t t', PF Θ' ρ' s c fds f t t' ↔ PF Θ' ρ' s c fds' f t t' := by
    intro k' Θ' ρ' hρ' s c f fds fds' hpre t t'
    obtain ⟨_, hPR2⟩ := hPR Θ' (Ren.comp ρ' ρ) (hρ'.comp hρ)
    obtain ⟨P, h1, h2⟩ := hFR Θ' _ _ hρ'.wf hPR2 s c f fds fds' hpre
    constructor
    · rintro ⟨_, P', h', hP'⟩
      exact ⟨_, P, h2, (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
    · rintro ⟨_, P', h', hP'⟩
      exact ⟨_, P, h1, (TyB2.det hE h' h2 hρ'.wf t t').1 hP'⟩
  let X : Expr ζ 0 k := .ind (η.map p.sigs) s ls
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (ps₁ i))))
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (is₁ i))))
  refine ⟨fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t', ?_, ?_⟩
  · rw [TyB2_eq]
    exact .ind PF hns' hl' Dρ.left .refl (hF _ true rfl) hresp fun _ _ => Iff.rfl
  · have h := TyB2.congr (P := fun t t' => E[Θ] ⊢ t ≡ t' : _ ∧
        IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t')
      (by rw [TyB2_eq]
          exact .ind PF hns' hl' Dρ.right .refl (hF _ false rfl) hresp fun _ _ => Iff.rfl)
      (Q := fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ IndEl E Θ (η.map p.sigs) ls (PF Θ Ren.id) s t t')
      fun t t' => ⟨fun h => ⟨hconv.symm.conv h.1, h.2⟩, fun h => ⟨hconv.conv h.1, h.2⟩⟩
    exact h

/-- **Validity of `indDF` at a structure from the relation of the field types** (a block of level
other than `0`). The relations at `ind ps₁` and at `ind ps₂` compare the projections taken with
`ps₁` resp. `ps₂`; `TyB2.proj_params` moves a projection between the two convertible parameter
vectors, and the respect premise moves the earlier fields. -/
theorem indDF_struct_fieldTyRel_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀}
    (p : E₀.as ⟶ E.as) {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    {s : Fin ι.nsorts} {c₀ : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hlev : (E₀.get η).block.level{ls} ≠ .zero) (hst₀ : (E₀.get η).block.IsStructure s c₀)
    (hFR : FieldTyRel E (η.map p.sigs) ls)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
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
  have hl' : (E.get (η.map p.sigs)).block.level{ls} ≠ .zero := by rw [hlevm]; exact hlev
  -- the parameters, related at every typed renaming
  have hPR : ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren m k'), TRen E Θ' Δ ρ' →
      ParRelL E (E.get (η.map p.sigs)).block ls Θ'
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (fun q => Norm.ren ρ' (((ps₂ q).map p.sigs).subst σ')) ∧
        ParRelL E (E.get (η.map p.sigs)).block ls Θ'
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ)) := by
    intro k' Θ' ρ' hρ'
    have key : ∀ q, ∃ (K : Nat) (P : Expr ζ 0 k' → Expr ζ 0 k' → Prop),
        TyB2 E K Θ' ((E.get (η.map p.sigs)).block.paramType ls
          (fun q => Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ)) q) P ∧
        P (Norm.ren ρ' (((ps₁ q).map p.sigs).subst σ))
          (Norm.ren ρ' (((ps₂ q).map p.sigs).subst σ')) := by
      intro q
      obtain ⟨K, P, h1, _, h3⟩ := ihps q Δ σ σ' hs
      obtain ⟨P', g1, g2⟩ := TyB2.mono hE h1 hs.1 hρ'
      refine ⟨K, P', ?_, g2 _ _ h3⟩
      rw [hblk]
      simpa only [Norm.ren, Inductive.paramType_subst, Inductive.paramType_map] using g1
    refine ⟨key, fun q => ?_⟩
    obtain ⟨K, P, h1, h2⟩ := key q
    exact ⟨K, P, h1, TyB2.trans hE h1 hρ'.wf h2 (TyB2.symm hE h1 hρ'.wf h2)⟩
  simp only [Expr.map, Expr.subst]
  rw [← hlevm]
  refine ⟨_, _, tyB2_sort _ (Nat.lt_succ_self _), tyB2_sort _ (Nat.lt_succ_self _), D, ?_,
    neCompat2_whnf (.ind _ _ _ _ _) (.ind _ _ _ _ _) (fun h => by cases h) (fun h => by cases h)⟩
  intro k Θ ρ hρ
  have Dρ := hρ.defeq D
  simp only [ren, Expr.subst] at Dρ ⊢
  have hconv := TypeEq.ofDefEq Dρ
  let PF : KFRel ζ ι k := fun {k'} Θ' ρ' s c fds f t t' => ∃ (K : Nat)
    (P : Expr ζ 0 k' → Expr ζ 0 k' → Prop), TyB2 E K Θ'
      (fieldTy E (η.map p.sigs) s c ls
        (fun q => Norm.ren (Ren.comp ρ' ρ) (((ps₁ q).map p.sigs).subst σ)) fds f) P ∧ P t t'
  have hF : ∀ (ps : Fin ι.nparams → Expr ζ 0 m) (j : Bool),
      (ps = if j then (fun q => ((ps₁ q).map p.sigs).subst σ)
        else (fun q => ((ps₂ q).map p.sigs).subst σ')) →
      ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' →
        ∀ s c f (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 k'), PreRel (PF Θ' ρ') s c fds fds f →
          TyB2U E (lev (E.get (η.map p.sigs)).block.level{ls})
            (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Θ'
            (fieldTy E (η.map p.sigs) s c ls (fun q => Norm.ren ρ' (Norm.ren ρ (ps q))) fds f)
            (PF Θ' ρ' s c fds f) := by
    intro ps j hps k' Θ' ρ' hρ' s c f fds hpre
    have hc : (fun q => Norm.ren ρ' (Norm.ren ρ (ps q))) =
        fun q => Norm.ren (Ren.comp ρ' ρ) (ps q) := funext fun q => ren_ren _ _ _
    rw [hc, ← TyB2_eq]
    obtain ⟨hPR1, hPR2⟩ := hPR Θ' (Ren.comp ρ' ρ) (hρ'.comp hρ)
    cases j with
    | true =>
      subst hps
      obtain ⟨P, h1, _⟩ := hFR Θ' _ _ hρ'.wf hPR2 s c f fds fds hpre
      exact TyB2.congr h1 fun t t' => ⟨fun h => ⟨_, P, h1, h⟩,
        fun ⟨_, P', h', hP'⟩ => (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
    | false =>
      subst hps
      obtain ⟨P, h1, h2⟩ := hFR Θ' _ _ hρ'.wf hPR1 s c f fds fds hpre
      exact TyB2.congr h2 fun t t' => ⟨fun h => ⟨_, P, h1, h⟩,
        fun ⟨_, P', h', hP'⟩ => (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
  have hresp : ∀ {k' : Nat} (Θ' : Ctx ζ 0 0 k') (ρ' : Ren k k'), TRen E Θ' Θ ρ' →
      ∀ s c f (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 k'),
        PreRel (PF Θ' ρ') s c fds fds' f →
        ∀ t t', PF Θ' ρ' s c fds f t t' ↔ PF Θ' ρ' s c fds' f t t' := by
    intro k' Θ' ρ' hρ' s c f fds fds' hpre t t'
    obtain ⟨_, hPR2⟩ := hPR Θ' (Ren.comp ρ' ρ) (hρ'.comp hρ)
    obtain ⟨P, h1, h2⟩ := hFR Θ' _ _ hρ'.wf hPR2 s c f fds fds' hpre
    constructor
    · rintro ⟨_, P', h', hP'⟩
      exact ⟨_, P, h2, (TyB2.det hE h' h1 hρ'.wf t t').1 hP'⟩
    · rintro ⟨_, P', h', hP'⟩
      exact ⟨_, P, h1, (TyB2.det hE h' h2 hρ'.wf t t').1 hP'⟩
  -- the structure and the two parameter vectors at `Θ`
  have hstm : (E.get (η.map p.sigs)).block.IsStructure s c₀ := by
    rw [hblk]; exact hst₀.map p.sigs
  have hΘ := hρ.wf
  have e1 : ∀ q, E[Θ] ⊢ Norm.ren ρ (((ps₁ q).map p.sigs).subst σ) ≡
      Norm.ren ρ (((ps₂ q).map p.sigs).subst σ') :
      (E.get (η.map p.sigs)).block.paramType ls
        (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) q := fun q => by
    have h0 : E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
        (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q := by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
    have := hρ.defeq h0
    simpa only [Norm.ren, Inductive.paramType_subst] using this
  have hB := (hE.entryWF (η.map p.sigs)).block
  have hps₁ : ∀ q, E[Θ] ⊢ Norm.ren ρ (((ps₁ q).map p.sigs).subst σ) :
      (E.get (η.map p.sigs)).block.paramType ls
        (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) q := fun q => (e1 q).left
  have hps₂ : ∀ q, E[Θ] ⊢ Norm.ren ρ (((ps₂ q).map p.sigs).subst σ') :
      (E.get (η.map p.sigs)).block.paramType ls
        (fun q => Norm.ren ρ (((ps₂ q).map p.sigs).subst σ')) q := fun q =>
    (Inductive.paramType_congr hB q e1).conv (e1 q).right
  have e1' : ∀ q, E[Θ] ⊢ Norm.ren ρ (((ps₂ q).map p.sigs).subst σ') ≡
      Norm.ren ρ (((ps₁ q).map p.sigs).subst σ) :
      (E.get (η.map p.sigs)).block.paramType ls
        (fun q => Norm.ren ρ (((ps₂ q).map p.sigs).subst σ')) q := fun q =>
    (Inductive.paramType_congr hB q e1).conv (e1 q).symm
  -- the projections taken with the two parameter vectors are related to the same terms
  have hmove : ∀ (ps ps' : Fin ι.nparams → Expr ζ 0 k),
      (∀ q, E[Θ] ⊢ ps q ≡ ps' q : (E.get (η.map p.sigs)).block.paramType ls ps q) →
      ∀ {t t' : Expr ζ 0 k}, E[Θ] ⊢ t ≡ t' : .ind (η.map p.sigs) s ls ps hstm.indices →
      StructEl E (η.map p.sigs) hstm ls ps (PF Θ Ren.id) t t' →
      StructEl E (η.map p.sigs) hstm ls ps' (PF Θ Ren.id) t t' := by
    intro ps ps' hpp t t' htt hse
    -- each projection with `ps` is related to the one with `ps'`
    have hD : ∀ f, PF Θ Ren.id s c₀ (fun g => hstm.projTerm (η.map p.sigs) ls ps g t) f
        (hstm.projTerm (η.map p.sigs) ls ps f t) (hstm.projTerm (η.map p.sigs) ls ps' f t) := by
      intro f
      obtain ⟨K, P, hT, hxx⟩ := hse.1 f
      exact ⟨K, P, hT, TyB2.proj_params hE hT hΘ hstm f hl' hpp htt.left hxx⟩
    have hpre : ∀ f, PreRel (PF Θ Ren.id) s c₀
        (fun g => hstm.projTerm (η.map p.sigs) ls ps g t)
        (fun g => hstm.projTerm (η.map p.sigs) ls ps' g t) f := fun f g _ => hD g
    refine ⟨fun f => ?_, fun f => ?_⟩
    · obtain ⟨K, P, hT, hxx'⟩ := hD f
      exact (hresp Θ Ren.id (TRen.id hΘ) s c₀ f _ _ (hpre f) _ _).1
        ⟨K, P, hT, TyB2.trans hE hT hΘ (TyB2.symm hE hT hΘ hxx') hxx'⟩
    · obtain ⟨K, P, hT, hxx'⟩ := hD f
      obtain ⟨K₂, P₂, hT₂, hxy⟩ := hse.2 f
      have hxy' := TyB2.proj_params hE hT₂ hΘ hstm f hl' hpp htt.right hxy
      have hxx₂ := (TyB2.det hE hT hT₂ hΘ _ _).1 hxx'
      exact (hresp Θ Ren.id (TRen.id hΘ) s c₀ f _ _ (hpre f) _ _).1
        ⟨K₂, P₂, hT₂, TyB2.trans hE hT₂ hΘ (TyB2.symm hE hT₂ hΘ hxx₂) hxy'⟩
  let X : Expr ζ 0 k := .ind (η.map p.sigs) s ls
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (ps₁ i))))
    (fun i => Expr.subst (renS ρ) (Expr.subst σ (Expr.map p.sigs (is₁ i))))
  have hXi : X = .ind (η.map p.sigs) s ls
      (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) hstm.indices := by
    simp only [X]; rw [← hstm.indices_eq]
  refine ⟨fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ StructEl E (η.map p.sigs) hstm ls
    (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) (PF Θ Ren.id) t t', ?_, ?_⟩
  · rw [TyB2_eq]
    exact .struct hstm PF hps₁ hl' Dρ.left .refl
      (fun Θ' ρ' hρ' f fds pre => hF _ true rfl Θ' ρ' hρ' s c₀ f fds pre)
      (fun Θ' ρ' hρ' f fds fds' pre t t' => hresp Θ' ρ' hρ' s c₀ f fds fds' pre t t')
      fun _ _ => Iff.rfl
  · have h := TyB2.congr (P := fun t t' => E[Θ] ⊢ t ≡ t' : _ ∧ StructEl E (η.map p.sigs) hstm ls
        (fun q => Norm.ren ρ (((ps₂ q).map p.sigs).subst σ')) (PF Θ Ren.id) t t')
      (by rw [TyB2_eq]
          exact .struct hstm PF hps₂ hl' Dρ.right .refl
            (fun Θ' ρ' hρ' f fds pre => hF _ false rfl Θ' ρ' hρ' s c₀ f fds pre)
            (fun Θ' ρ' hρ' f fds fds' pre t t' => hresp Θ' ρ' hρ' s c₀ f fds fds' pre t t')
            fun _ _ => Iff.rfl)
      (Q := fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ StructEl E (η.map p.sigs) hstm ls
        (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) (PF Θ Ren.id) t t')
      fun t t' => ⟨fun h => ⟨hconv.symm.conv h.1,
          hmove _ _ e1' (by rw [← hstm.indices_eq]; exact h.1) h.2⟩,
        fun h => ⟨hconv.conv h.1, hmove _ _ e1 (by rw [hXi] at h; exact h.1) h.2⟩⟩
    exact h

/-- **Validity of `indDF` from the relation of the field types**, at every block of level other
than `0`: `indDF_fieldTyRel_valid` without structure constructor,
`indDF_struct_fieldTyRel_valid` at a structure. -/
theorem indDF_fieldTyRel_valid_all {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀}
    (p : E₀.as ⟶ E.as) {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hlev : (E₀.get η).block.level{ls} ≠ .zero) (hFR : FieldTyRel E (η.map p.sigs) ls)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
  by_cases hns : ∀ s c, ¬ (E₀.get η).block.IsStructure s c
  · exact indDF_fieldTyRel_valid hE p hlev hns hFR ihps ihis
  · obtain ⟨s', c, hst⟩ : ∃ s' c, (E₀.get η).block.IsStructure s' c := by
      by_contra h
      exact hns fun s c hc => h ⟨s, c, hc⟩
    obtain rfl := hst.sort_unique s
    exact indDF_struct_fieldTyRel_valid hE p hlev hst hFR ihps ihis

end NaturalModel.Norm
