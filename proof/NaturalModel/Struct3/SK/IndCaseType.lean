import MetaleanExt.StructSemantics.IndCaseType
import NaturalModel.Struct3.SK.IndCaseIHTele

import NaturalModel.Struct3.SK.IndCaseIHTele
import MetaleanExt.StructSemantics.IndCaseIHTele

/-!
# Toward `CaseRule`: the case type

* `Block.ctorVal_mem`: the value of a constructor at field values and members of the types of the
  recursive fields is a member of the type former at the target indices;
* `den_caseType`: the value of the case type at a valuation of the case telescope is the motive at
  the target indices and the value of the constructor.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

namespace Block

open Metalean.StructSemantics.Block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {S : SmallModelK M}

/-- **The constructor value is a member of the type former.** -/
theorem ctorVal_mem (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hF : FieldsOK E M H I us pv s c fv) {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    (hrv : ∀ f, M.Mem (rv f) (piLv E M H us (fieldCtx I s c) ((I.ctors s c).recursive f).tele
      (I.level.eval us) (Fin.append pv fv) fun tv =>
        treeTy E M H I us pv S (srcIdx E M H I us pv s c fv f tv))) :
    M.Mem (ctorVal E M H I us pv S s c fv rv)
      (M.decode (indVal E M H I us pv S s (tgt E M H I us pv s c fv))) := by
  have hRm : ∀ f tv, CtxVal E M H us (fieldCtx I s c ++ ((I.ctors s c).recursive f).tele)
      (Fin.append (Fin.append pv fv) tv) →
      M.Mem (appChain (rv f) tv) ⟨I.level.eval us, treeTy E M H I us pv S
        (srcIdx E M H I us pv s c fv f tv)⟩ := fun f tv htv =>
    mem_appChain_piLv hE _ (fieldTele_ok hI s c f) (fieldTele_sem hE hI HS s c f) (hrv f) tv htv
  generalize hL : I.level.eval us = L
  cases L with
  | zero =>
    unfold ctorVal indVal
    simp only [hL]
    rw [M.decode_tyVal, M.mem_zero]
    refine ⟨rfl, ?_⟩
    rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
    refine ⟨IW.sup _ ⟨c, fv, hF, rfl⟩ fun b => Classical.choice ?_⟩
    have h := hRm b.1 b.2.1 b.2.2
    unfold treeTy indVal at h
    simp only [hL] at h
    rw [hL] at h
    rw [M.decodeAt_tyVal', M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at h
    exact h.2
  | succ k =>
    have hs : ∀ x, S.Small k (Tree E M H I us pv x) := fun x => small_tree_of_wf S hE hI HS hL pv x
    have hRec : RecOK E M H I us pv S k hs s c fv rv := by
      intro f tv htv
      have h := hRm f tv htv
      unfold treeTy indVal at h
      simp only [hL, dif_pos (hs _)] at h
      rw [hL] at h
      rwa [M.decodeAt_tyVal'] at h
    unfold ctorVal indVal
    simp only [hL, dif_pos hs, dif_pos (And.intro hF hRec), dif_pos (hs _), M.decode_tyVal]
    exact ⟨_, rfl⟩

end Block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}

section block

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- The case type is a type of the motive level. -/
theorem caseType_typed {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t) :
    E[Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms s c] ⊢
      (E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s c :
        .sort l := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (c := c) hΓ hps hms).appendCtxWF hΓ
  exact hB.caseType_typed hΓ hps hms

/-- **The value of the case type** at a valuation of the case telescope. -/
theorem den_caseType {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv ihv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps
        ms s c) ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s c)
      (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) =
    M.app (appChain (den E M H ν Γ (ms s) γ)
        (Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv))
      (Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S s c fv
        rv) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (c := c) hΓ hps hms).appendCtxWF hΓ
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hih := TeleWF.appendCtxWF ((hB.ctors s c).ihTele hΓ hps hms) hΓ₂
  -- the arguments
  have hpar : ∀ p, den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c) ((ι.ctors s c).caseParams ps p)
      (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) = den E M H ν Γ (ps p) γ := by
    intro p
    unfold CtorSig.caseParams
    rw [Inductive.caseTele, ← Tele.append_assoc]
    rw [den_wkN hE (CtorWF.fieldParams _ p fun p => hps p) _ _ hih,
      den_fieldParams pre hE hΓ hps γ fv rv p]
  have hfd : ∀ f, den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c) ((ι.ctors s c).caseOrdinary f)
      (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) = fv f := by
    intro f
    unfold CtorSig.caseOrdinary
    rw [Inductive.caseTele, ← Tele.append_assoc]
    rw [den_wkN hE ((hB.ctors s c).fieldOrdinary f hps) _ _ hih]
    have := congrFun (den_fieldSubst pre hE hΓ hps (H := H) (ν := ν) γ fv rv) (Fin.natAdd _ f)
    rw [Fin.append_right, Fin.append_right] at this
    exact this
  have hrc : ∀ f, den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c) ((ι.ctors s c).caseRecursive f)
      (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) = rv f := by
    intro f
    unfold CtorSig.caseRecursive
    rw [Inductive.caseTele, ← Tele.append_assoc]
    rw [den_wkN hE ((hB.ctors s c).fieldRecursive f hΓ hps) _ _ hih]
    unfold CtorSig.fieldRecursive
    rw [den_var, Fin.append_right]
  have hmot : den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c)
      ((((ms s).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN (ι.ctors s c).nrecFields)
      (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) = den E M H ν Γ (ms s) γ := by
    rw [Inductive.caseTele, ← Tele.append_assoc]
    rw [den_wkN hE (CtorWF.fieldMotive _ s fun t => hms t) _ _ hih]
    exact congrFun (den_fieldMotive pre hE hΓ hps hms (H := H) (ν := ν) γ fv rv) s
  have htgt : (fun i => den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c)
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ((ι.ctors s c).caseParams ps)
        (ι.ctors s c).caseOrdinary i) (Fin.append (Fin.append (Fin.append γ fv) rv) ihv)) =
      Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv := by
    funext i
    rw [tgt_eq_of_sound pre hX hE hE₀ hΓcase (fun p => Inductive.caseParams_congr p hps)
      (hB.caseOrdinary_typed · hps) _ i]
    congr 1
    · exact funext hpar
    · exact funext hfd
  unfold Inductive.caseType Inductive.motiveResult
  rw [den_app, den_apps, hmot, htgt, den_ctor, hX.ctor Head.here]
  congr 1
  change Block.ctorVal E₀ M H₀ I₀ _ _ S s c _ _ = _
  rw [funext hpar, funext hfd, funext hrc]

end block

end NaturalModel.Struct3.SK
