import MetaleanExt.StructSemantics.IndCaseRec
import NaturalModel.Struct3.SK.IndCaseFields

import NaturalModel.Struct3.SK.IndCaseFields
import MetaleanExt.StructSemantics.IndCaseFields
import NaturalModel.Struct3.SK.IndCase
import MetaleanExt.StructSemantics.IndCase

/-!
# Toward `CaseRule`: the recursive fields of the case telescope

In `Γ ++ ordinaryFieldTele` at the substitution `ps.wkN ++ boundVars` for the fields:

* `den_boundSubst`: its value at `γ ++ fv` is `den ps γ ++ fv`;
* `ctxVal_recFieldTele`: valuations of the recursive field telescope are members of the semantic
  types `piLv` of the recursive fields of the block;
* `semTele_recFieldTele`: it is semantically typed.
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

omit hX hE₀ in
include hE in
theorem den_boundSubst {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj) :
    (fun v => den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps)
      (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) v) (Fin.append γ fv)) =
      Fin.append (fun p => den E M H ν Γ (ps p) γ) fv := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓΔ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  funext v
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left]
    exact den_wkN hE (hps p) γ _ hΓΔ fv
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    unfold Expr.boundVars
    rw [den_var]
    exact Fin.append_right γ fv i

include hX hE hE₀

/-- The substitution for the fields is a valuation of the fields of the block. -/
theorem boundSubst_val {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    (γ' : Fin (n + (ι.ctors s c).nfields) → M.Obj)
    (hγ' : CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) γ') :
    CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
      (fun v => den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps)
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) v) γ') := by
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
  rw [← Fin.append_castAdd_natAdd (f := γ')] at hγ' ⊢
  have hγ := ctxVal_append_left _ _ _ hγ'
  have hF := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ _).1 hγ'
  rw [den_boundSubst pre hE hΓ hps, ctxVal_instLevel hE ls ν hΘ, block_of_pre pre,
    ctx_map_eq pre hX hE hE₀]
  exact (ctxVal_block pre hX hE hE₀ hctx₀ _).2 hF

theorem boundVars_typed {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (f : Fin (ι.ctors s c).nfields) :
    E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps] ⊢ Expr.boundVars n (ι.ctors s c).nfields 0 f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          fun previous => Expr.boundVars n (ι.ctors s c).nfields 0 (previous.castLE f.isLt.le)) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hv := (hB.ctors s c).boundOrdinarySubstWF (η := Head.here.map pre.sigs) hps
    (Fin.natAdd ι.nparams f)
  rw [Ctx.get_subst _ _ _ _ (by omega) rfl, ← Ctx.entry_instL] at hv
  have hb : ι.nparams ≤ (Fin.natAdd ι.nparams f).val := by
    simp
  rw [Ctx.entry_append_right (E.get (Head.here.map pre.sigs)).block.params _
    (by omega) hb (by omega)] at hv
  simpa using hv

/-- The types of the recursive fields in the case telescope are well-typed. -/
theorem recFieldTypes_typed {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (f : Fin (ι.ctors s c).nrecFields) :
    ∃ l, E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps] ⊢
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0)) : .sort l := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  exact (hB.ctors s c).recursiveFieldExpr rfl f hΓ₁
    (Inductive.paramArgs_wkN' (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
      (Head.here.map pre.sigs) ls ps) hps)
    (boundVars_typed pre hX hE hE₀ hps)

/-- **Valuations of the recursive fields** of the case telescope of a valid block. -/
theorem ctxVal_recFieldTele (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hF : Block.FieldsOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
          (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) _ le_rfl)
      (Fin.append (Fin.append γ fv) rv) ↔
    ∀ f, M.Mem (rv f) (piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
      ((I₀.ctors s c).recursive f).tele (I₀.level.eval fun i => (ls i).eval ν)
      (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
      fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv
          f tv)) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have hγ₁ := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
  have hts := recFieldTypes_typed pre hX hE hE₀ hΓ hps (s := s) (c := c)
  change CtxVal E M H ν (_ ++ Ctx.ofTypes fun f => _) _ ↔ _
  rw [ctxVal_ofTypes hE hΓ₁ _ (fun f => by simpa using hts f)]
  have hpv : ∀ p, den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
      (Head.here.map pre.sigs) ls ps) ((ps p).wkN (ι.ctors s c).nfields) (Fin.append γ fv) =
      den E M H ν Γ (ps p) γ := fun p => den_wkN hE (hps p) γ _ hΓ₁ fv
  constructor
  · rintro ⟨-, h⟩ f
    have hd := decode_instantiatedType pre hX hE hE₀ hΓ₁
      (Inductive.paramArgs_wkN' (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) hps)
      ((hB.ctors s c).boundOrdinarySubstWF (η := Head.here.map pre.sigs) hps)
      (boundSubst_val pre hX hE hE₀ hΓ hps ihps) f (hts f) HS hγ₁ _ fv hpv
      (den_boundSubst pre hE hΓ hps γ fv)
    have := h f
    simp only [Fin.castLE_refl] at this
    rwa [hd] at this
  · intro h
    refine ⟨hγ₁, fun f => ?_⟩
    have hd := decode_instantiatedType pre hX hE hE₀ hΓ₁
      (Inductive.paramArgs_wkN' (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) hps)
      ((hB.ctors s c).boundOrdinarySubstWF (η := Head.here.map pre.sigs) hps)
      (boundSubst_val pre hX hE hE₀ hΓ hps ihps) f (hts f) HS hγ₁ _ fv hpv
      (den_boundSubst pre hE hΓ hps γ fv)
    simp only [Fin.castLE_refl]
    rw [hd]
    exact h f

/-- **The recursive field telescope** of the case telescope is semantically typed. -/
theorem semTele_recFieldTele (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p)) :
    SemTele E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps)
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
          (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) _ le_rfl) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have hts := recFieldTypes_typed pre hX hE hE₀ hΓ hps (s := s) (c := c)
  change SemTele E M H ν _ (Ctx.ofTypes fun f => _)
  refine semTele_ofTypes hE hΓ₁ _ fun f => ?_
  obtain ⟨lr, hlr⟩ := hts f
  refine ⟨lr, by simpa using hlr, fun γ' hγ' => ?_⟩
  simp only [Fin.castLE_refl]
  exact instantiatedType_tyVal pre hX hE hE₀ hΓ₁
    (Inductive.paramArgs_wkN' (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
      (Head.here.map pre.sigs) ls ps) hps)
    ((hB.ctors s c).boundOrdinarySubstWF (η := Head.here.map pre.sigs) hps)
    (boundSubst_val pre hX hE hE₀ hΓ hps ihps) f HS hlr γ' hγ'

end block

end NaturalModel.Struct3.SK
