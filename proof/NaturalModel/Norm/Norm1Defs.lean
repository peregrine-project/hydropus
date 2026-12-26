import NaturalModel.Norm.Norm1Glue

/-!
# Definitions (δ) by recursion over the environment

`fundP`: the fundamental lemma for derivations in a prefix `E₀` of `E`, mapped into `E`, under
the hypothesis that the definitions of `E₀` (mapped into `E`) are elements of their types.
`defRed`: by recursion over the prefixes of `E` (each definition's value is typed in the prefix
before it, `EntryWF`), every definition of a core environment is an element of its type; this
discharges the hypothesis `DefRed` of `fund`.
-/

namespace NaturalModel.Norm

open Metalean CategoryTheory

variable {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ}

theorem map_constType (p : E₀.as ⟶ E.as) {n : Nat} {kind : ConstKind} {k : Nat}
    (η : Head ζ₀ (.const kind k)) (ls : Fin k → Level 0) :
    ((E₀.get η).constType{ls}.wkClosed : Expr ζ₀ 0 n).map p.sigs =
      (E.get (η.map p.sigs)).constType{ls}.wkClosed := by
  rw [Env.get_map]; simp [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply]

theorem map_defValue (p : E₀.as ⟶ E.as) {n : Nat} {k : Nat} (η : Head ζ₀ (.const .def k))
    (ls : Fin k → Level 0) :
    ((E₀.get η).defValue{ls}.wkClosed : Expr ζ₀ 0 n).map p.sigs =
      (E.get (η.map p.sigs)).defValue{ls}.wkClosed := by
  rw [Env.get_map]; simp [← dsimp% (Entry.defValueNatTrans _).naturality_apply]

/-- The definitions of the prefix `E₀`, mapped into `E`, are elements of their types. -/
def DefRedP (E : Env ζ) (p : E₀.as ⟶ E.as) : Prop :=
  ∀ {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level 0) {n : Nat}
    (Δ : Ctx ζ 0 0 n), E[Δ] ⊢ ok →
    Red E Δ ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
      ((E.get (η.map p.sigs)).defValue{ls}.wkClosed)

section
variable (hE : EnvWF E) (hC : CoreSigs ζ) (hO : NormCoreOpen E) (p : E₀.as ⟶ E.as)
  (hDP : DefRedP E p)
include hE hC hO hDP

/-- The fundamental lemma for derivations in a prefix of `E`, mapped into `E`. -/
theorem fundP {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {e₁ e₂ t : Expr ζ₀ 0 n} (d : E₀[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (σ : Subst ζ 0 n m), SemSub E Δ (Γ.map p.sigs) σ →
      Red E Δ ((t.map p.sigs).subst σ) ((e₁.map p.sigs).subst σ) ∧
        Red E Δ ((t.map p.sigs).subst σ) ((e₂.map p.sigs).subst σ) := by
  induction d with
  | @var n Γ v l _ =>
    intro m Δ σ hs
    have h := hs.2 v
    rw [Ctx.get_map] at h
    exact ⟨h, h⟩
  | symm _ ih => intro m Δ σ hs; exact (ih Δ σ hs).symm
  | trans _ _ ih₁ ih₂ => intro m Δ σ hs; exact ⟨(ih₁ Δ σ hs).1, (ih₂ Δ σ hs).2⟩
  | sortDF => intro m Δ σ hs; exact ⟨red_sort _, red_sort _⟩
  | @constDF n nlevels kind Γ η ls l htype ih =>
    intro m Δ σ hs
    rw [map_constType]
    simp only [Expr.map, Expr.subst, Expr.wkClosed_subst]
    have hred : Red E Δ ((E.get (η.map p.sigs)).constType{ls}.wkClosed)
        (.const (η.map p.sigs) ls) := by
      cases kind with
      | «axiom» => exact (hC.not_axiom (η.map p.sigs)).elim
      | «opaque» =>
        have hT := (ih Δ σ hs).1
        rw [map_constType, Expr.wkClosed_subst] at hT
        obtain ⟨P, hP⟩ := Red.sort_ty hE hO hT hs.1
        have hNe := NeK.opaque hE (Δ := Δ) (η.map p.sigs) ls
        exact ⟨_, P, hP, (Ty.reflect_reify hE _ hP hs.1).1 _ hNe, hNe.typed hs.1⟩
      | «def» =>
        obtain ⟨u, hu⟩ : E[Δ] ⊢ (E.get (η.map p.sigs)).constType{ls}.wkClosed typ :=
          (hE.entryWF _).constType ls
        exact (hDP η ls Δ hs.1).sat hE hs.1
          (Defeq.delta hu ((hE.entryWF _).defValue ls)).symm
    exact ⟨hred, hred⟩
  | indDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | ctorDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | recrDF => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | etaStruct => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | iota => exact (hC.not_ind (‹Head ζ₀ (.inductive _)›.map p.sigs)).elim
  | quotDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotMkDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotLiftDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIndDF => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIota => exact (hC.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | appDF ht ht' hf ha hres _ iht' ihf iha _ =>
    intro m Δ σ hs
    refine both_of_left hE hs ((Defeq.appDF ht ht' hf ha hres).map p) ?_
    simp only [Expr.map_inst]
    rw [Expr.inst_subst]
    have hf' := (ihf Δ σ hs).1
    have ha' := (iha Δ σ hs).1
    simp only [Expr.map] at hf'
    have hcod := (iht' Δ _ (hs.extend ha')).1
    obtain ⟨P, hP⟩ := Red.sort_ty hE hO hcod hs.1
    rw [← subst_lift_inst] at hP
    exact red_app hE hO hs.1 hf' ha' hP
  | lamDF ht ht'₁ ht'₂ he₁ he₂ iht iht'₁ _ ihe₁ _ =>
    intro m Δ σ hs
    refine both_of_left hE hs ((Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).map p) ?_
    have ht₀ := ht.map p
    have ht'₀ := ht'₁.map p
    have he₀ := he₁.map p
    have hσ := SubstWF.lift ⟨_, ht₀.left⟩ hs.substWF
    exact pi_red hE hs.1 (iht Δ σ hs).1.typed (ht'₀.substitution hσ) (he₀.left.substitution hσ)
      (fun Θ ρ hρ => by
        rw [ren_subst]; exact Red.sort_ty hE hO (iht Θ _ (hs.mono hρ)).1 hρ.wf)
      (fun Θ ρ a hρ ha => by
        rw [cod_subst]; rw [ren_subst] at ha
        exact Red.sort_ty hE hO
          (iht'₁ Θ _ ((hs.mono hρ).extend ha)).1 hρ.wf)
      (fun Θ ρ a hρ ha => by
        rw [cod_subst, cod_subst]; rw [ren_subst] at ha
        exact (ihe₁ Θ _ ((hs.mono hρ).extend ha)).1)
  | forallEDF ht ht'₁ ht'₂ iht iht'₁ _ =>
    intro m Δ σ hs
    have D := (Defeq.forallEDF ht ht'₁ ht'₂).map p
    refine both_of_left hE hs D ?_
    have ht₀ := ht.map p
    have ht'₀ := ht'₁.map p
    have hσ := SubstWF.lift ⟨_, ht₀.left⟩ hs.substWF
    exact Red.of_ty_sort (D.substitution hs.substWF).left
      (pi_ty hE (iht Δ σ hs).1.typed (ht'₀.left.substitution hσ)
        (fun Θ ρ hρ => by
          rw [ren_subst]; exact Red.sort_ty hE hO (iht Θ _ (hs.mono hρ)).1 hρ.wf)
        (fun Θ ρ a hρ ha => by
          rw [cod_subst]; rw [ren_subst] at ha
          exact Red.sort_ty hE hO
            (iht'₁ Θ _ ((hs.mono hρ).extend ha)).1 hρ.wf))
  | defeqDF ht _ _ ihe =>
    intro m Δ σ hs
    have ht₀ := ht.map p
    have hT := TypeEq.ofDefEq (ht₀.substitution hs.substWF)
    exact ⟨(ihe Δ σ hs).1.satTy hE hs.1 hT, (ihe Δ σ hs).2.satTy hE hs.1 hT⟩
  | beta ht ht' he' he htype hbody _ _ _ _ _ ihbody =>
    intro m Δ σ hs
    exact both_of_right hE hs ((Defeq.beta ht ht' he' he htype hbody).map p) (ihbody Δ σ hs).1
  | zeta ht hv hr hbody _ _ _ ihbody =>
    intro m Δ σ hs
    exact both_of_right hE hs ((Defeq.zeta ht hv hr hbody).map p) (ihbody Δ σ hs).1
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    intro m Δ σ hs
    exact both_of_right hE hs ((Defeq.eta ht ht' htw hew he).map p) (ihe Δ σ hs).1
  | proofIrrel _ _ _ _ ih₁ ih₂ =>
    intro m Δ σ hs
    exact ⟨(ih₁ Δ σ hs).1, (ih₂ Δ σ hs).1⟩
  | delta htype hval _ ihval =>
    intro m Δ σ hs
    exact both_of_right hE hs ((Defeq.delta htype hval).map p) (ihval Δ σ hs).1

end


theorem closed_subst {m : Nat} (X : Expr ζ 0 0) (σ : Subst ζ 0 0 m) : X.subst σ = X.wkClosed :=
  Expr.wkClosed_subst X σ

/-- Every definition of every prefix, mapped into `E`, is an element of its type: by strong
induction on the length of the prefix (`EnvWF.def_spec` types the value in a shorter prefix). -/
theorem defRedP (hE : EnvWF E) (hC : CoreSigs ζ) (hO : NormCoreOpen E) (N : Nat) :
    ∀ {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as), ζ₀.length ≤ N → DefRedP E pre := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ζ₀ E₀ pre hN k η ls n Δ hΔ
    obtain ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := EnvWF.def_spec (hE.comap pre) pre η
    have ih' : DefRedP E (pre₂ ≫ pre) := ih ζ₂.length (by omega) E₂ (pre₂ ≫ pre) le_rfl
    have h := (fundP hE hC hO (pre₂ ≫ pre) ih' (he.instLevel ls) Δ (fun v => v.elim0)
      ⟨hΔ, fun v => v.elim0⟩).1
    rw [hget]
    simp only [closed_subst, Expr.map_instL] at h
    exact h

/-- The definitions of a core environment are elements of their types. -/
theorem defRed (hE : EnvWF E) (hC : CoreSigs ζ) (hO : NormCoreOpen E) : DefRed E := by
  intro k η ls n Δ hΔ
  exact defRedP hE hC hO ζ.length E (𝟙 E.as) le_rfl η ls Δ hΔ

end NaturalModel.Norm
