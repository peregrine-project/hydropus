import MetaleanExt.StructSemantics.IndCaseIHTele
import NaturalModel.Struct3.SK.IndCaseIH

import NaturalModel.Struct3.SK.IndCaseIH
import MetaleanExt.StructSemantics.IndCaseIH

/-!
# Toward `CaseRule`: the context of the fields

Facts in `Γ ++ fieldTele` at the substitution `fieldParams ps ++ fieldOrdinary`: its values at
`γ ++ fv ++ rv`, the valuations of the context, the soundness of the weakened parameters and motives
and of the recursive field variables.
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
theorem den_fieldParams {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) (p : Fin ι.nparams) :
    den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors s c).fieldParams ps p)
      (Fin.append (Fin.append γ fv) rv) = den E M H ν Γ (ps p) γ := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  unfold CtorSig.fieldParams
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ ⊢
  rw [den_wkN hE ((hps p).wkN (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
    (Head.here.map pre.sigs) ls ps)) _ _ hΓ₂, den_wkN hE (hps p) γ _ hΓ₁]

omit hX hE₀ in
include hE in
theorem den_fieldSubst {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    (fun v => den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps)
      (Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary v)
      (Fin.append (Fin.append γ fv) rv)) = Fin.append (fun p => den E M H ν Γ (ps p) γ) fv := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  funext v
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left]
    exact den_fieldParams pre hE hΓ hps γ fv rv p
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
    have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
    unfold CtorSig.fieldOrdinary
    rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ ⊢
    have hv : E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps] ⊢ Expr.var (Fin.natAdd n i) :
        Ctx.get (Fin.natAdd n i) (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) := hΓ₁.var _
    rw [den_wkN hE hv _ _ hΓ₂, den_var, Fin.append_right]

include hX hE hE₀

/-- **Valuations of the context of the fields.** -/
theorem ctxVal_fieldCtx (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (Fin.append (Fin.append γ fv) rv) ↔
      CtxVal E M H ν Γ γ ∧
      Block.FieldsOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv ∧
      ∀ f, M.Mem (rv f) (piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
        ((I₀.ctors s c).recursive f).tele (I₀.level.eval fun i => (ls i).eval ν)
        (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
        fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv
            f tv)) := by
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  constructor
  · intro h
    have h1 := ctxVal_append_left _ _ _ h
    have hγ := ctxVal_append_left _ _ _ h1
    have hF := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).1 h1
    exact ⟨hγ, hF, (ctxVal_recFieldTele pre hX hE hE₀ HS hΓ hps ihps hγ hF rv).1 h⟩
  · rintro ⟨hγ, hF, hrv⟩
    exact (ctxVal_recFieldTele pre hX hE hE₀ HS hΓ hps ihps hγ hF rv).2 hrv

/-- The substitution for the fields of the case telescope is a valuation of the fields. -/
theorem fieldSubst_val (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    (γ₂ : Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) → M.Obj)
    (hγ₂ : CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) γ₂) :
    CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
      (fun v => den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps)
        (Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary v) γ₂) := by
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
  rw [← Fin.append_castAdd_natAdd (f := γ₂)] at hγ₂ ⊢
  generalize (fun i => γ₂ (Fin.castAdd _ i)) = γ₁ at hγ₂ ⊢
  generalize (fun i => γ₂ (Fin.natAdd _ i)) = rv at hγ₂ ⊢
  rw [← Fin.append_castAdd_natAdd (f := γ₁)] at hγ₂ ⊢
  generalize (fun i => γ₁ (Fin.castAdd _ i)) = γ at hγ₂ ⊢
  generalize (fun i => γ₁ (Fin.natAdd _ i)) = fv at hγ₂ ⊢
  obtain ⟨-, hF, -⟩ := (ctxVal_fieldCtx pre hX hE hE₀ HS hΓ hps ihps γ fv rv).1 hγ₂
  rw [den_fieldSubst pre hE hΓ hps, ctxVal_instLevel hE ls ν hΘ, block_of_pre pre,
    ctx_map_eq pre hX hE hE₀]
  exact (ctxVal_block pre hX hE hE₀ hctx₀ _).2 hF

/-- The weakened parameters are sound in the context of the fields. -/
theorem fieldParams_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p)) (p : Fin ι.nparams) :
    Sound E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors s c).fieldParams ps p)
      ((ι.ctors s c).fieldParams ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ((ι.ctors s c).fieldParams ps) p) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ ⊢
  have h1 := sound_wkN hE (hps p) (ihps p) _ hΓ₁
  have h2 := sound_wkN hE ((hps p).wkN (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
    (Head.here.map pre.sigs) ls ps)) h1 _ hΓ₂
  unfold CtorSig.fieldParams
  simpa using h2

/-- The weakened motives are sound in the context of the fields. -/
theorem fieldMotive_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (ihms : ∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)) (t : Fin ι.nsorts) :
    Sound E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (((ms t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      (((ms t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls
        ((ι.ctors s c).fieldParams ps) l t) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ ⊢
  have h1 := sound_wkN hE (hms t) (ihms t) _ hΓ₁
  have h2 := sound_wkN hE ((hms t).wkN (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
    (Head.here.map pre.sigs) ls ps)) h1 _ hΓ₂
  unfold CtorSig.fieldParams
  simpa using h2

omit hX hE₀ in
include hE in
theorem den_fieldMotive {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (γ : Fin n → M.Obj) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (rv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    (fun t => den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (((ms t).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      (Fin.append (Fin.append γ fv) rv)) = fun t => den E M H ν Γ (ms t) γ := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  funext t
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ ⊢
  rw [den_wkN hE ((hms t).wkN (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
    (Head.here.map pre.sigs) ls ps)) _ _ hΓ₂, den_wkN hE (hms t) γ _ hΓ₁]

/-- The recursive field variables are sound in the context of the fields. -/
theorem fieldRecursive_sound (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    (f : Fin (ι.ctors s c).nrecFields) :
    Sound E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors s c).fieldRecursive f)
      ((ι.ctors s c).fieldRecursive f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ((ι.ctors s c).fieldParams ps)
        (Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary)) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  intro γ₂ hγ₂
  refine ⟨rfl, ?_⟩
  have hd := decode_instantiatedType pre hX hE hE₀ hΓ₂ (CtorWF.fieldParams _ · hps)
    ((hB.ctors s c).fieldTargetSubst hps) (fieldSubst_val pre hX hE hE₀ HS hΓ hps ihps) f
    ⟨_, (Defeq.regular ((hB.ctors s c).fieldRecursive f hΓ hps)).choose_spec⟩ HS hγ₂
  rw [← Fin.append_castAdd_natAdd (f := γ₂)] at hγ₂ hd ⊢
  generalize (fun i => γ₂ (Fin.castAdd _ i)) = γ₁ at hγ₂ hd ⊢
  generalize (fun i => γ₂ (Fin.natAdd _ i)) = rv at hγ₂ hd ⊢
  rw [← Fin.append_castAdd_natAdd (f := γ₁)] at hγ₂ hd ⊢
  generalize (fun i => γ₁ (Fin.castAdd _ i)) = γ at hγ₂ hd ⊢
  generalize (fun i => γ₁ (Fin.natAdd _ i)) = fv at hγ₂ hd ⊢
  obtain ⟨-, -, hrv⟩ := (ctxVal_fieldCtx pre hX hE hE₀ HS hΓ hps ihps γ fv rv).1 hγ₂
  rw [hd _ fv (den_fieldParams pre hE hΓ hps γ fv rv) (den_fieldSubst pre hE hΓ hps γ fv rv)]
  unfold CtorSig.fieldRecursive
  rw [den_var, Fin.append_right]
  exact hrv f

theorem ihTypes_typed {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t) (f : Fin (ι.ctors s c).nrecFields) :
    ∃ l', E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps] ⊢
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ihType ls ps ms f : .sort l' := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  exact ((hB.ctors s c).recursive f).ihType rfl (by simp)
    (TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ)
    (CtorWF.fieldMotive _ · hms) ((hB.ctors s c).fieldTargetSubst hps)
    ((hB.ctors s c).fieldRecursive f hΓ hps)

/-- **Valuations of the induction hypotheses** of the case telescope of a valid block. -/
theorem ctxVal_ihTele (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (ihms : ∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t))
    {γ : Fin n → M.Obj} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    (hγ₂ : CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (Fin.append (Fin.append γ fv) rv))
    (ihv : Fin (ι.ctors s c).nrecFields → M.Obj) :
    CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele
          ls ps ms) (Fin.append (Fin.append (Fin.append γ fv) rv) ihv) ↔
      ∀ f, M.Mem (ihv f) (piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
        ((I₀.ctors s c).recursive f).tele (l.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
        fun tv => motiveFam (l.eval ν) (fun t => den E M H ν Γ (ms t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv f tv)
          (appChain (rv f) tv)) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := s) (c := c)
  unfold Ctor.ihTele
  rw [ctxVal_ofTypes hE hΓ₂ _ hts]
  have hd : ∀ f, M.decode (den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihType
          ls ps ms f) (Fin.append (Fin.append γ fv) rv)) =
      piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
        ((I₀.ctors s c).recursive f).tele (l.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
        fun tv => motiveFam (l.eval ν) (fun t => den E M H ν Γ (ms t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv f tv)
          (appChain (rv f) tv) := by
    intro f
    have h := decode_ihType pre hX hE hE₀ hΓ₂ (CtorWF.fieldParams _ · hps)
      (fieldParams_sound pre hX hE hE₀ hΓ hps ihps) (CtorWF.fieldMotive _ · hms)
      (fieldMotive_sound pre hX hE hE₀ hΓ hps hms ihms) ((hB.ctors s c).fieldTargetSubst hps)
      (fieldSubst_val pre hX hE hE₀ HS hΓ hps ihps) (fun p => Fin.append_left _ _ p) f
      ((hB.ctors s c).fieldRecursive f hΓ hps) (fieldRecursive_sound pre hX hE hE₀ HS hΓ hps ihps f)
      HS hγ₂ _ fv (den_fieldParams pre hE hΓ hps γ fv rv) (den_fieldSubst pre hE hΓ hps γ fv rv)
    rw [den_fieldMotive pre hE hΓ hps hms γ fv rv] at h
    have hr : den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) ((ι.ctors s c).fieldRecursive f)
        (Fin.append (Fin.append γ fv) rv) = rv f := by
      unfold CtorSig.fieldRecursive
      rw [den_var, Fin.append_right]
    rw [hr] at h
    exact h
  constructor
  · rintro ⟨-, h⟩ f
    rw [← hd f]
    exact h f
  · intro h
    exact ⟨hγ₂, fun f => by rw [hd f]; exact h f⟩

/-- **The induction hypotheses** of the case telescope are semantically typed. -/
theorem semTele_ihTele (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (ihms : ∀ t, Sound E M H ν Γ (ms t) (ms t) ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)) :
    SemTele E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele
          ls ps ms) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hts := ihTypes_typed pre hX hE hE₀ hΓ hps hms (s := s) (c := c)
  unfold Ctor.ihTele
  refine semTele_ofTypes hE hΓ₂ _ fun f => ?_
  obtain ⟨l', hl'⟩ := hts f
  exact ⟨l', hl', ihType_tyVal pre hX hE hE₀ hΓ₂ (CtorWF.fieldParams _ · hps)
    (fieldParams_sound pre hX hE hE₀ hΓ hps ihps) (CtorWF.fieldMotive _ · hms)
    (fieldMotive_sound pre hX hE hE₀ hΓ hps hms ihms) ((hB.ctors s c).fieldTargetSubst hps)
    (fieldSubst_val pre hX hE hE₀ HS hΓ hps ihps) (fun p => Fin.append_left _ _ p) f
    ((hB.ctors s c).fieldRecursive f hΓ hps) (fieldRecursive_sound pre hX hE hE₀ HS hΓ hps ihps f)
    HS hl'⟩

end block

end NaturalModel.Struct3.SK
