import NaturalModel.Struct3.SK.IndCaseRule

/-!
# The types of the entries of the case telescope, as semantic telescopes of the block

For a valid block added to an environment, at a valuation `γ ++ fv ++ rv`: the type of the
recursive field `f` read in `Γ ++ ordinaryFieldTele` is `recFieldTy`'s `piLv` over the block's
telescope of `f` with the tree types at the end (`decode_recEntry`), and the type of the induction
hypothesis of `f` read in `Γ ++ fieldTele` is the `piLv` with the motive family at the end
(`decode_ihEntry`). Both are extracted from `ctxVal_recFieldTele` and `ctxVal_ihTele`.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- **The type of a recursive field in the case telescope.** -/
theorem decode_recEntry (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hF : Block.FieldsOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv)
    (f : Fin (ι.ctors s c).nrecFields) :
    M.decode (den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Fin.append (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0)))
      (Fin.append γ fv)) =
    piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
      ((I₀.ctors s c).recursive f).tele (I₀.level.eval fun i => (ls i).eval ν)
      (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
      fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv
          f tv) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  · have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
    have hγ₁ := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
    have hts := recFieldTypes_typed pre hX hE hE₀ hΓ hps (s := s) (c := c)
    have hpv : ∀ p, den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) ((ps p).wkN (ι.ctors s c).nfields) (Fin.append γ fv) =
        den E M H ν Γ (ps p) γ := fun p => den_wkN hE (hps p) γ _ hΓ₁ fv
    exact decode_instantiatedType pre hX hE hE₀ hΓ₁
      (Inductive.paramArgs_wkN' (Δ := ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
        (Head.here.map pre.sigs) ls ps) hps)
      ((hB.ctors s c).boundOrdinarySubstWF (η := Head.here.map pre.sigs) hps)
      (boundSubst_val pre hX hE hE₀ hΓ hps ihps) f (hts f) HS hγ₁ _ fv hpv
      (den_boundSubst pre hE hΓ hps γ fv)

/-- **The type of an induction hypothesis in the case telescope.** -/
theorem decode_ihEntry (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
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
    (f : Fin (ι.ctors s c).nrecFields) :
    M.decode (den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps) (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihType
          ls ps ms f) (Fin.append (Fin.append γ fv) rv)) =
      piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c)
        ((I₀.ctors s c).recursive f).tele (l.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fv)
        fun tv => motiveFam (l.eval ν) (fun t => den E M H ν Γ (ms t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c fv f tv)
          (appChain (rv f) tv) := by
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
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

end NaturalModel.Struct3.SK
