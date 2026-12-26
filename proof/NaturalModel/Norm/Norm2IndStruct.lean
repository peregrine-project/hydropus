import NaturalModel.Norm.Norm2BinFund
import NaturalModel.Norm.Norm2CoRed

/-!
# `indDF` at structures whose fields are parameters

`indDF_paramStruct_valid`: the inductive type of a structure of a block of level other than `0`
whose ordinary fields are parameters (`ParamStruct`; `Prod α β`) is valid at its sort. As in
`indDF_param_valid`, the field relations are the parameters' relations, given by their
validity. The relation at `ind ps₁` and that at `ind ps₂` compare the projections taken with
`ps₁` resp. `ps₂`; `TyB2.proj_params` moves them between the two convertible parameter
vectors, so both relations are one.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory Relation

variable {ζ ζ₀ : Sigs}

/-- **Validity of `indDF` for structures whose ordinary fields are parameters** (of a block of
level other than `0`; each ordinary field's type is a parameter whose type is a sort below the
block's level, as in `Prod α β`). -/
theorem indDF_paramStruct_valid {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n}
    (hlev : (E₀.get η).block.level{ls} ≠ .zero) (hpf : ParamStruct (E₀.get η).block ls s)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i)) :
    ValidP E p Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort (E₀.get η).block.level{ls}) := by
  obtain ⟨⟨c₀, hst₀⟩, hpar₀⟩ := hpf
  have hpar : ∀ s' (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
      ∃ (q : Fin ι.nparams) (lq : Level ι.nlevels),
        (((E₀.get η).block.ctors s' c).ordinary f).type = .var (Fin.castAdd f.val q) ∧
        (E₀.get η).block.params.entry (Nat.zero_le q.val) q.isLt = .sort lq ∧
        lq{ls} ≤ (E₀.get η).block.level{ls} := by
    intro s' c f
    obtain rfl := hst₀.sort_unique s'
    exact hpar₀ c f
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
  have hU0 : ∀ (l : Level 0) (hl : lev l < lev (E.get (η.map p.sigs)).block.level{ls}) {n : Nat}
      (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n), UnivB2 E l Γ A A' → UnivB2 E l Γ A' A :=
    fun _ _ _ _ _ _ h => h.symm
  have hUt0 : ∀ (l : Level 0) (hl : lev l < lev (E.get (η.map p.sigs)).block.level{ls}) {n : Nat}
      (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n), E[Γ] ⊢ ok → UnivB2 E l Γ A A' →
        UnivB2 E l Γ A' A'' → UnivB2 E l Γ A A'' :=
    fun _ _ _ _ _ _ _ _ h h' => h.trans hE h'
  -- the projections taken with the two parameter vectors are related to the same terms
  have hmove : ∀ (ps ps' : Fin ι.nparams → Expr ζ 0 k),
      (∀ q, E[Θ] ⊢ ps q ≡ ps' q : (E.get (η.map p.sigs)).block.paramType ls ps q) →
      ∀ {t t' : Expr ζ 0 k}, E[Θ] ⊢ t ≡ t' : .ind (η.map p.sigs) s ls ps hstm.indices →
      StructEl E (η.map p.sigs) hstm ls ps (PF Θ Ren.id) t t' →
      StructEl E (η.map p.sigs) hstm ls ps' (PF Θ Ren.id) t t' := by
    intro ps ps' hpp t t' htt hse
    have key : ∀ f, PF Θ Ren.id s c₀ (fun g => hstm.projTerm (η.map p.sigs) ls ps' g t) f
          (hstm.projTerm (η.map p.sigs) ls ps' f t) (hstm.projTerm (η.map p.sigs) ls ps' f t) ∧
        PF Θ Ren.id s c₀ (fun g => hstm.projTerm (η.map p.sigs) ls ps' g t) f
          (hstm.projTerm (η.map p.sigs) ls ps' f t) (hstm.projTerm (η.map p.sigs) ls ps' f t') := by
      intro f
      obtain ⟨P, h1, -, hP⟩ := hPF Θ Ren.id (TRen.id hΘ) s c₀ f
      have hper := TyB2U.per hE hU0 hUt0 (by rw [TyB2_eq] at h1; exact h1) hΘ
      have a1 := (hP (fun g => hstm.projTerm (η.map p.sigs) ls ps g t) _ _).2 (hse.2 f)
      have b1 := TyB2.proj_params hE h1 hΘ hstm f hl' hpp htt.right a1
      have b2 := TyB2.proj_params hE h1 hΘ hstm f hl' hpp htt.left (hper.1 _ _ b1)
      have b3 := hper.1 _ _ b2
      exact ⟨(hP (fun g => hstm.projTerm (η.map p.sigs) ls ps' g t) _ _).1
          (hper.2 _ _ _ b3 (hper.1 _ _ b3)),
        (hP (fun g => hstm.projTerm (η.map p.sigs) ls ps' g t) _ _).1 b3⟩
    exact ⟨fun f => (key f).1, fun f => (key f).2⟩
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
      (fun _ _ _ _ _ _ _ _ _ => Iff.rfl) fun _ _ => Iff.rfl
  · have h := TyB2.congr (P := fun t t' => E[Θ] ⊢ t ≡ t' : _ ∧ StructEl E (η.map p.sigs) hstm ls
        (fun q => Norm.ren ρ (((ps₂ q).map p.sigs).subst σ')) (PF Θ Ren.id) t t')
      (by rw [TyB2_eq]
          exact .struct hstm PF hps₂ hl' Dρ.right .refl
            (fun Θ' ρ' hρ' f fds pre => hF _ false rfl Θ' ρ' hρ' s c₀ f fds pre)
            (fun _ _ _ _ _ _ _ _ _ => Iff.rfl) fun _ _ => Iff.rfl)
      (Q := fun t t' => E[Θ] ⊢ t ≡ t' : X ∧ StructEl E (η.map p.sigs) hstm ls
        (fun q => Norm.ren ρ (((ps₁ q).map p.sigs).subst σ)) (PF Θ Ren.id) t t')
      fun t t' => ⟨fun h => ⟨hconv.symm.conv h.1,
          hmove _ _ e1' (by rw [← hstm.indices_eq]; exact h.1) h.2⟩,
        fun h => ⟨hconv.conv h.1, hmove _ _ e1 (by rw [hXi] at h; exact h.1) h.2⟩⟩
    exact h

end NaturalModel.Norm
