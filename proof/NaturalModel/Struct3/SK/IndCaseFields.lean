import MetaleanExt.StructSemantics.IndCaseFields
import NaturalModel.Struct3.SK.IndIdx

import NaturalModel.Struct3.SK.IndIdx
import MetaleanExt.StructSemantics.IndIdx
import MetaleanExt.StructSemantics.TeleGen

/-!
# Toward `CaseRule`: the ordinary fields of the case telescope

For a valid block, read in a context `Γ` at parameter terms `ps`:

* `ctxVal_ordinaryFieldTele`: valuations of `Γ ++ ordinaryFieldTele` are the valuations of `Γ`
  extended by field values of the block (`FieldsOK`);
* `semTele_ordinaryFieldTele`: the ordinary field telescope is semantically typed.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}

section block

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

theorem paramSubst_val {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    (γ : Fin n → M.Obj) (hγ : CtxVal E M H ν Γ γ) :
    CtxVal E M H ν ((E.get (Head.here.map pre.sigs)).block.params{ls})
      (fun v => den E M H ν Γ (ps v) γ) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  exact ctxVal_subst hE hΓ γ _ (CtxWF.instLevel ls hpar) (Inductive.paramSubstEq hps) fun v => by
    have h := (ihps v γ hγ).2
    rw [← Ctx.get_instL]
    rwa [← Inductive.paramType_eq_get_subst] at h

/-- **Valuations of the ordinary fields** of a constructor of a valid block, read in `Γ`. -/
theorem ctxVal_ordinaryFieldTele {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) (fv : Fin (ι.ctors s c).nfields → M.Obj) :
    CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) (Fin.append γ fv) ↔
      Block.FieldsOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx₀ : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar₀
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
  have hTW := TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial)
    ((hB.ctors s c).ordinaryTeleAux _ le_rfl)
  have hΓΔ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have h := ctxVal_substN hE (CtxWF.instLevel ls hpar) (Inductive.paramSubstEq hps) hγ
    (paramSubst_val pre hX hE hE₀ hΓ hps ihps γ hγ) _ hTW hΓΔ fv
  refine h.trans ?_
  rw [← Ctx.instL_append, ctxVal_instLevel hE ls ν hΘ, block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  exact ctxVal_block pre hX hE hE₀ hctx₀ _

/-- **The ordinary field telescope** of a constructor of a valid block is semantically typed. -/
theorem semTele_ordinaryFieldTele (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p)) :
    SemTele E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hTW := TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial)
    ((hB.ctors s c).ordinaryTeleAux _ le_rfl)
  have hΓΔ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have hsemB : SemTele E M H (Level.eval ν ∘ ls) (E.get (Head.here.map pre.sigs)).block.params
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele := by
    have h0 := semTele_of_sound (ν := Level.eval ν ∘ ls) hE₀' (HS _) hpar₀
      ((hI₀.ctors s c).ordinaryTeleAux _ le_rfl)
    have h1 := semTele_map (stepE E₀ (.inductive I₀))
      (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
        (H₀.extends_snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀))) hE₀ hpar₀
      ((hI₀.ctors s c).ordinaryTeleAux _ le_rfl) h0
    have h2 := semTele_map pre hX hE (CtxWF.map (stepE E₀ (.inductive I₀)) hpar₀)
      (TeleWF.map (stepE E₀ (.inductive I₀)) ((hI₀.ctors s c).ordinaryTeleAux _ le_rfl)) h1
    rw [block_of_pre pre]
    change SemTele E M H _ (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) I₀.params))
      ((((I₀.ctors s c).map (stepP (sig := .inductive ι))).map pre.sigs).ordinaryTeleAux _ le_rfl)
    rw [← Ctor.ordinaryTeleAux_map, ← Ctor.ordinaryTeleAux_map]
    exact h2
  exact semTele_substN hE (CtxWF.instLevel ls hpar) (Inductive.paramSubstEq hps)
    (fun γ' hγ' => paramSubst_val pre hX hE hE₀ hΓ hps ihps γ' hγ') _ hTW hΓΔ
    (semTele_instLevel hE ls ν hpar ((hB.ctors s c).ordinaryTeleAux _ le_rfl) hsemB)

end block

end NaturalModel.Struct3.SK
