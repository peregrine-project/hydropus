import NaturalModel.Struct3.AppTeleDep
import NaturalModel.Struct3.SK.GenNDCtor

/-!
# Realizers of the fields of a constructor, read in the case telescope

`relTele_fields`: for a constructor of a valid block, realizers `ws` of field values `fv`, each at
the value of its field type in the block (in the field telescope of the block, at the parameter
values and the earlier fields), are realizers of a valuation of the ordinary field telescope read
in `Γ` (`RelTele`). Field types may depend on the earlier fields. With `comp_appTele` this is the
step from the relation of a tree to the case body for constructors with dependent fields.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams)

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {ρ : RParams} {S' : AsmStruct M (kleene.{w} ρ)}


/-- **A substitution definitionally equal to a typed one is typed.** -/
theorem SubstEq.toRight {ℓ m k : Nat} {Θ : Ctx ζ ℓ 0 m} {Γ : Ctx ζ ℓ 0 k}
    (hΘ : E[Θ] ⊢ ok) {σ₁ σ₂ : Subst ζ ℓ m k} (hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Θ) : E[Γ] ⊢ σ₂ ⊣ Θ := by
  intro v
  obtain ⟨l, hT⟩ := Defeq.regular (hΘ.var v)
  exact .defeqDF (Defeq.substitution_congr hΘ hσ hT) (hσ v).right

section block

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

theorem relTele_fields {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (ws : Fin (ι.ctors s c).nfields → LBTerm) (hws : ∀ f, Val ρ (ws f))
    (hrel : ∀ f : Fin (ι.ctors s c).nfields, S'.RelO (M.decode (den E₀ M H₀ (Level.eval ν0 ∘ ls)
      (I₀.params ++ (I₀.ctors s c).ordinaryTeleAux f.val f.isLt.le) ((I₀.ctors s c).ordinary f).type
      (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) (fun i : Fin f.val => fv (i.castLE f.isLt.le)))))
      (fv f) (ws f)) :
    ∀ (count : Nat) (h : count ≤ (ι.ctors s c).nfields),
      RelTele E M H ρ S' Γ γ count
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTeleAux
          (Head.here.map pre.sigs) ls ps count h)
        (fun i => fv (i.castLE h)) (fun i => ws (i.castLE h)) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  intro count
  induction count with
  | zero => intro h; exact RelTele.nil _ _
  | succ count ih =>
    intro h
    have hlt : count < (ι.ctors s c).nfields := h
    have e : ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTeleAux
        (Head.here.map pre.sigs) ls ps (count + 1) h =
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTeleAux
          (Head.here.map pre.sigs) ls ps count hlt.le).snoc
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary ⟨count, hlt⟩).type{ls}.subst
            (Subst.liftN ps count)) := rfl
    rw [e]
    refine RelTele.snoc (ih hlt.le) (hws _) ?_
    have hTW := ((hB.ctors s c).ordinaryTeleAux count hlt.le).instLevel
      (Q := fun _ => True) ls (fun _ => trivial)
    have hΓΔ := TeleWF.appendCtxWF (hTW.substitution (Inductive.paramSubstEq hps).left) hΓ
    have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux count hlt.le] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
    have hty := ((hB.ctors s c).ordinary ⟨count, hlt⟩).typeExact
    have htyL : E[((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux count hlt.le){ls}] ⊢
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary ⟨count, hlt⟩).type{ls} :
          (Expr.sort _){ls} := Defeq.instLevel ls hty
    rw [Ctx.instL_append] at htyL
    have h1 := den_subst_liftN (M := M) (H := H) (ν := ν0) hE (CtxWF.instLevel ls hpar)
      (Inductive.paramSubstEq hps).left hTW hΓΔ htyL γ (fun i : Fin count => fv (i.castLE hlt.le))
    have h2 := den_instLevel M H ls ν0 hE hΘ hty
      (Fin.append (fun v => den E M H ν0 Γ (ps v) γ) (fun i : Fin count => fv (i.castLE hlt.le)))
    rw [Ctx.instL_append] at h2
    have hbo := block_of_pre pre
    have hc : (E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux count hlt.le =
        ((I₀.params ++ (I₀.ctors s c).ordinaryTeleAux count hlt.le).map
          (stepP (sig := .inductive ι))).map pre.sigs := by
      rw [hbo]
      simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
      rfl
    have ht : (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary ⟨count, hlt⟩).type =
        ((((I₀.ctors s c).ordinary ⟨count, hlt⟩).type).map (stepP (sig := .inductive ι))).map
          pre.sigs := by
      rw [hbo]
      rfl
    have hctx₀ : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTeleAux count hlt.le] ⊢ ok :=
      TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar₀
    have h3 := den_block pre hX hE hE₀ hctx₀ ((hI₀.ctors s c).ordinary ⟨count, hlt⟩).typeExact
      (ν := Level.eval ν0 ∘ ls)
      (Fin.append (fun v => den E M H ν0 Γ (ps v) γ) (fun i : Fin count => fv (i.castLE hlt.le)))
    rw [← hc, ← ht] at h3
    exact (congrArg (fun o => S'.RelO (M.decode o) (fv ⟨count, hlt⟩) (ws ⟨count, hlt⟩))
      (h1.trans (h2.trans h3))).mpr (hrel ⟨count, hlt⟩)

/-- **The value of a field type of a constructor node**: the field type of the block instantiated
at the arguments `ps` and the earlier fields `fds` has the value of the block's field type at the
parameter values and the values of `fds`, given `Fin.append ps fds` typed as a substitution into
the field telescope. -/
theorem den_fieldType {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields)
    (fds : Fin f.val → Expr ζ 0 n)
    (hσ : E[Γ] ⊢ (Fin.append ps fds : Subst ζ 0 (ι.nparams + f.val) n) ⊣
      ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le){ls})
    (γ : Fin n → M.Obj) :
    den E M H ν0 Γ ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fds)) γ =
      den E₀ M H₀ (Level.eval ν0 ∘ ls) (I₀.params ++ (I₀.ctors s c).ordinaryTeleAux f.val f.isLt.le)
        ((I₀.ctors s c).ordinary f).type
        (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) (fun i => den E M H ν0 Γ (fds i) γ)) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
  have hty := ((hB.ctors s c).ordinary f).typeExact
  have htyL := Defeq.instLevel ls hty
  rw [den_subst hE (CtxWF.instLevel ls hΘ) hΓ hσ htyL γ]
  have hv : (fun v => den E M H ν0 Γ ((Fin.append ps fds : Subst ζ 0 (ι.nparams + f.val) n) v) γ) =
      Fin.append (fun p => den E M H ν0 Γ (ps p) γ) (fun i => den E M H ν0 Γ (fds i) γ) := by
    funext v
    cases v using Fin.addCases with
    | left v => simp only [Fin.append_left]
    | right i => simp only [Fin.append_right]
  rw [hv, den_instLevel M H ls ν0 hE hΘ hty]
  have hbo := block_of_pre pre
  have hc : (E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le =
      ((I₀.params ++ (I₀.ctors s c).ordinaryTeleAux f.val f.isLt.le).map
        (stepP (sig := .inductive ι))).map pre.sigs := by
    rw [hbo]
    simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
    rfl
  have ht : (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type =
      ((((I₀.ctors s c).ordinary f).type).map (stepP (sig := .inductive ι))).map pre.sigs := by
    rw [hbo]
    rfl
  have hctx₀ : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar₀
  have h3 := den_block pre hX hE hE₀ hctx₀ ((hI₀.ctors s c).ordinary f).typeExact
    (ν := Level.eval ν0 ∘ ls)
    (Fin.append (fun p => den E M H ν0 Γ (ps p) γ) (fun i => den E M H ν0 Γ (fds i) γ))
  rw [← hc, ← ht] at h3
  exact h3

omit hX hE hE₀ in
/-- **The parameters and the earlier fields of a constructor node, typed as a substitution into
the field telescope**, from the typing of each field at its instantiated field type. -/
theorem fieldsSubst {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :
    ∀ (count : Nat) (h : count ≤ (ι.ctors s c).nfields) (fds : Fin count → Expr ζ 0 n),
      (∀ i : Fin count, E[Γ] ⊢ fds i :
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary (i.castLE h)).type{ls}.subst
          (Fin.append ps fun j : Fin i.val => fds (j.castLE (by omega)))) →
      E[Γ] ⊢ (Fin.append ps fds : Subst ζ 0 (ι.nparams + count) n) ⊣
        ((E.get (Head.here.map pre.sigs)).block.params ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux count h){ls}
  | 0, _, fds, _ => by
    have e : (Fin.append ps fds : Subst ζ 0 (ι.nparams + 0) n) = ps :=
      funext fun i => Fin.append_left ps fds i
    rw [e]
    exact (Inductive.paramSubstEq hps).left
  | count + 1, h, fds, hfds => by
    have e : (Fin.append ps fds : Subst ζ 0 (ι.nparams + (count + 1)) n) =
        Subst.extend (Fin.append ps (Fin.init fds) : Subst ζ 0 (ι.nparams + count) n)
          (fds (Fin.last count)) := by
      conv_lhs => rw [← Fin.snoc_init_self fds]
      exact Fin.append_snoc ps (Fin.init fds) (fds (Fin.last count))
    rw [e]
    exact SubstEq.extend (hfds (Fin.last count))
      (fieldsSubst hps count (by omega) (Fin.init fds) fun i => hfds i.castSucc)

omit hX hE hE₀ in
/-- **Two-sided version of `fieldsSubst`**: definitionally equal parameters and fields give
definitionally equal substitutions into the field telescope. -/
theorem fieldsSubst2 {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p) :
    ∀ (count : Nat) (h : count ≤ (ι.ctors s c).nfields) (fds₁ fds₂ : Fin count → Expr ζ 0 n),
      (∀ i : Fin count, E[Γ] ⊢ fds₁ i ≡ fds₂ i :
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary (i.castLE h)).type{ls}.subst
          (Fin.append ps₁ fun j : Fin i.val => fds₁ (j.castLE (by omega)))) →
      E[Γ] ⊢ (Fin.append ps₁ fds₁ : Subst ζ 0 (ι.nparams + count) n) ≡
        (Fin.append ps₂ fds₂ : Subst ζ 0 (ι.nparams + count) n) ⊣
        ((E.get (Head.here.map pre.sigs)).block.params ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux count h){ls}
  | 0, _, fds₁, fds₂, _ => by
    have e₁ : (Fin.append ps₁ fds₁ : Subst ζ 0 (ι.nparams + 0) n) = ps₁ :=
      funext fun i => Fin.append_left ps₁ fds₁ i
    have e₂ : (Fin.append ps₂ fds₂ : Subst ζ 0 (ι.nparams + 0) n) = ps₂ :=
      funext fun i => Fin.append_left ps₂ fds₂ i
    rw [e₁, e₂]
    exact Inductive.paramSubstEq hps
  | count + 1, h, fds₁, fds₂, hfds => by
    have e : ∀ (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (count + 1) → Expr ζ 0 n),
        (Fin.append ps fds : Subst ζ 0 (ι.nparams + (count + 1)) n) =
        Subst.extend (Fin.append ps (Fin.init fds) : Subst ζ 0 (ι.nparams + count) n)
          (fds (Fin.last count)) := by
      intro ps fds
      conv_lhs => rw [← Fin.snoc_init_self fds]
      exact Fin.append_snoc ps (Fin.init fds) (fds (Fin.last count))
    rw [e ps₁ fds₁, e ps₂ fds₂]
    exact SubstEq.extend (hfds (Fin.last count))
      (fieldsSubst2 hps count (by omega) (Fin.init fds₁) (Fin.init fds₂) fun i => hfds i.castSucc)

end block

end NaturalModel.Struct3.SK
