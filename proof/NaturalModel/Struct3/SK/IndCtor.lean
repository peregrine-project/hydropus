
import NaturalModel.Struct3.SK.IndClassical
import MetaleanExt.StructSemantics.IndClassical
import MetaleanExt.StructSemantics.CtxSubst
import MetaleanExt.StructSemantics.TeleSem

/-!
# Towards the constructor rule

`ctxVal_fields`: the values of sound parameters and fields form a valuation of the telescope of
the parameters and fields of a constructor, at the level valuation of the level arguments.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}

/-- **Valuations of the parameters and fields of a constructor.** -/
theorem ctxVal_fields (hE : EnvWF E) {η : Head ζ (.inductive ι)} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihfds : ∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    CtxVal E M H (Level.eval ν ∘ ls)
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele)
      (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ) := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hpar : E[(E.get η).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hctx : E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
  have hσ : E[Γ] ⊢ Fin.append ps₁ fds₁ ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} := fun v =>
    Ctor.forall_ordinarySubst (motive := fun e₁ _ T => E[Γ] ⊢ e₁ ≡ e₁ : T) (ps₂ := ps₁)
      (fds₂ := fds₁) le_rfl (fun p => (hps p).left) (fun f => (hfds f).left) v
  have hmem : ∀ v, M.Mem (den E M H ν Γ (Fin.append ps₁ fds₁ v) γ)
      (M.decode (den E M H ν Γ ((Ctx.get v (((E.get η).block.params ++
        ((E.get η).block.ctors s c).ordinaryTele){ls})).subst (Fin.append ps₁ fds₁)) γ)) :=
    fun v => (Ctor.forall_ordinarySubst (motive := fun e₁ e₂ T => Sound E M H ν Γ e₁ e₂ T)
      le_rfl ihps ihfds v γ hγ).2
  have h := ctxVal_subst hE hΓ γ _ (CtxWF.instLevel ls hctx) hσ hmem
  rw [ctxVal_instLevel hE ls ν hctx] at h
  have hfun : (fun v => den E M H ν Γ (Fin.append ps₁ fds₁ v) γ) =
      Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ := by
    funext v
    cases v using Fin.addCases <;> simp
  rwa [hfun] at h

theorem appendDen_eq {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b : Nat} (ps : Fin a → Expr ζ ℓ n)
    (fds : Fin b → Expr ζ ℓ n) (γ : Fin n → M.Obj) :
    (fun v => den E M H ν Γ (Fin.append ps fds v) γ) =
      Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ := by
  funext v
  cases v using Fin.addCases <;> simp

/-- The value of a term over the parameters and fields of a constructor, instantiated at the
level arguments and substituted by typed arguments, is its value at the values of the arguments. -/
theorem den_subst_fields (hE : EnvWF E) {η : Head ζ (.inductive ι)} {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    {e T : Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)}
    (he : E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele] ⊢ e : T)
    (γ : Fin n → M.Obj) :
    den E M H ν Γ (e{ls}.subst (Fin.append ps₁ fds₁)) γ =
      den E M H (Level.eval ν ∘ ls)
        ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele) e
        (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ) := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hpar : E[(E.get η).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hctx : E[(E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
  have hσ : E[Γ] ⊢ Fin.append ps₁ fds₁ ⊣
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} := fun v =>
    Ctor.forall_ordinarySubst (motive := fun e₁ _ T => E[Γ] ⊢ e₁ ≡ e₁ : T) (ps₂ := ps₁)
      (fds₂ := fds₁) le_rfl (fun p => (hps p).left) (fun f => (hfds f).left) v
  rw [den_subst hE (CtxWF.instLevel ls hctx) hΓ hσ (he.instLevel ls) γ, appendDen_eq,
    den_instLevel M H ls ν hE hctx he]

section block

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

theorem ctx_map_eq (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ((I₀.map stepP).map pre.sigs).params ++ (((I₀.map stepP).map pre.sigs).ctors s c).ordinaryTele =
      ((I₀.params ++ (I₀.ctors s c).ordinaryTele).map (stepP (sig := .inductive ι))).map
        pre.sigs := by
  simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
  rfl

/-- Sound parameters and fields of a constructor of a valid block are valid field values. -/
theorem fieldsOK_of_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p))
    (ihfds : ∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    Block.FieldsOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
      (fun f => den E M H ν Γ (fds₁ f) γ) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar
  have h := ctxVal_fields hE hΓ hps hfds ihps ihfds hγ
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀] at h
  exact (ctxVal_block pre hX hE hE₀ hctx _).1 h

/-- The target indices of a constructor of a valid block. -/
theorem tgt_eq_of_sound {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (γ : Fin n → M.Obj) (i : Fin (ι.nindices s)) :
    den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps₁ fds₁ i)
        γ =
      Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
        (fun f => den E M H ν Γ (fds₁ f) γ) i := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  unfold Ctor.targetIndex
  rw [den_subst_fields hE hΓ hps hfds (((hB.ctors s c).targetIndices) i) γ]
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  exact den_block pre hX hE hE₀ hctx ((hI₀.ctors s c).targetIndices i) _

/-- **The recursive fields of a constructor of a valid block**: applied to a valuation of their
telescope, they are members of the type of the child. -/
theorem recField_mem {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p))
    (ihfds : ∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    {g : Expr ζ ℓ n} (f : Fin (ι.ctors s c).nrecFields)
    (hg : E[Γ] ⊢ g : ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldExpr
      (Head.here.map pre.sigs) ls ps₁ fds₁ f)
    (ihg : Sound E M H ν Γ g g (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldExpr
      (Head.here.map pre.sigs) ls ps₁ fds₁ f))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ)
    (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj)
    (htv : CtxVal E₀ M H₀ (fun i => (ls i).eval ν)
      (I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele)
      (Fin.append (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ) tv)) :
    M.Mem (appChain (den E M H ν Γ g γ) tv)
      (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps₁ p) γ) S ((ι.ctors s c).recursiveTarget f)
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
          (fun f => den E M H ν Γ (fds₁ f) γ) f tv).2)) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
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
  have htele := ((hB.ctors s c).recursive f).tele
  have hσ : E[Γ] ⊢ Fin.append ps₁ fds₁ ⊣
      ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls} := fun v =>
    Ctor.forall_ordinarySubst (motive := fun e₁ _ T => E[Γ] ⊢ e₁ ≡ e₁ : T) (ps₂ := ps₁)
      (fds₂ := fds₁) le_rfl (fun p => (hps p).left) (fun f => (hfds f).left) v
  have hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
        (fun v => den E M H ν Γ (Fin.append ps₁ fds₁ v) γ') := fun γ' hγ' =>
    ctxVal_subst hE hΓ γ' _ (CtxWF.instLevel ls hΘ) hσ fun v =>
      (Ctor.forall_ordinarySubst (motive := fun e₁ e₂ T => Sound E M H ν Γ e₁ e₂ T) le_rfl
        ihps ihfds v γ' hγ').2
  obtain ⟨lr, hlr⟩ := Defeq.regular hg
  rw [Ctor.recursiveFieldExpr_eq] at hlr ihg
  obtain ⟨hΓΔ, uT, hT⟩ := Ctx.pi_isType_inv _ hΓ hlr
  have hsemE : SemTele E M H (Level.eval ν ∘ ls)
      ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele)
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele := by
    have h0 := semTele_of_sound (ν := Level.eval ν ∘ ls) hE₀' (HS _) hctx₀
      ((hI₀.ctors s c).recursive f).tele
    have h1 := semTele_map (stepE E₀ (.inductive I₀))
      (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
        (H₀.extends_snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀))) hE₀ hctx₀
      ((hI₀.ctors s c).recursive f).tele h0
    have h2 := semTele_map pre hX hE (CtxWF.map (stepE E₀ (.inductive I₀)) hctx₀)
      (TeleWF.map (stepE E₀ (.inductive I₀)) ((hI₀.ctors s c).recursive f).tele) h1
    rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
    exact h2
  have hsemΔ := semTele_substN hE (CtxWF.instLevel ls hΘ) hσ hσval _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ
    (semTele_instLevel hE ls ν hΘ htele hsemE)
  -- the type of the child is a type of the level of the block
  have hlev : uT.eval ν = I₀.level.eval (fun i => (ls i).eval ν) := by
    obtain ⟨_, _, _, _, hty⟩ := Defeq.ind_inv hT
    rw [TypeEq.sort_inj hE hΓΔ hty, Level.eval_inst, block_level_of_pre pre]
    rfl
  have hTsem : ∀ δ, CtxVal E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps₁ fds₁)) δ →
      ∃ cc, den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps₁ fds₁)) (.ind (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls
        (fun i => (ps₁ i).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          (Fin.append ps₁ fds₁))) δ = M.tyVal ⟨uT.eval ν, cc⟩ := by
    intro δ _
    rw [den_ind, hX.ind Head.here, hlev]
    exact Block.indVal_eq (S := S) fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
  -- the valuation of the telescope, read in `Γ`
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hvalE : CtxVal E M H (Level.eval ν ∘ ls)
      ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele)
      (Fin.append (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ) tv) := by
    rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
    change CtxVal E M H (Level.eval ν ∘ ls)
      (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
        (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
        Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _
    rw [← Ctx.map_append, ← Ctx.map_append]
    exact (ctxVal_block pre hX hE hE₀ hctx₀t _).2 htv
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  rw [← ctxVal_instLevel hE ls ν hΘt, Ctx.instL_append] at hvalE
  have htvΓ := (ctxVal_substN hE (CtxWF.instLevel ls hΘ) hσ hγ (hσval γ hγ) _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ tv).2
    (by rw [appendDen_eq]; exact hvalE)
  have hm := mem_appChain_pi hE _ hΓΔ hsemΔ hT hTsem (ihg γ hγ).2 tv htvΓ
  rw [den_ind, hX.ind Head.here] at hm
  have hpv : (fun p => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps₁ fds₁))
        ((ps₁ p).wkN ((ι.ctors s c).recursiveArity f)) (Fin.append γ tv)) =
      fun p => den E M H ν Γ (ps₁ p) γ :=
    funext fun p => den_wkN hE (hps p).left γ _ hΓΔ tv
  have hiv : (fun i => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps₁ fds₁))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          (Fin.append ps₁ fds₁) i) (Fin.append γ tv)) =
      (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
        (fun f => den E M H ν Γ (fds₁ f) γ) f tv).2 := by
    funext i
    have hidx := (((hB.ctors s c).recursive f).indices i)
    have hidx_ls := hidx.instLevel ls
    rw [Ctx.instL_append] at hidx_ls
    unfold RecField.instantiatedIndices RecField.instantiatedTelescope
    rw [den_subst_liftN hE (CtxWF.instLevel ls hΘ) hσ
      (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ hidx_ls γ tv,
      appendDen_eq, ← Ctx.instL_append, den_instLevel M H ls ν hE hΘt hidx]
    rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
    change den E M H (Level.eval ν ∘ ls)
      (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
        (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
        Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele))
      (Expr.map pre.sigs (Expr.map (stepP (sig := .inductive ι))
        (((I₀.ctors s c).recursive f).indices i))) _ = _
    rw [← Ctx.map_append, ← Ctx.map_append]
    exact den_block pre hX hE hE₀ hctx₀t ((((hI₀.ctors s c).recursive f).indices) i) _
  rw [hpv, hiv] at hm
  exact hm

end block

/-- **The constructor rule** of a valid block. -/
theorem BlockOK.sound_ctor {S : SmallModelK M} {R : RecrSem M} (hE : EnvWF E)
    {η : Head ζ (.inductive ι)} (hok : BlockOK S R E H η) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hfds : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))
    (hrec : ∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p))
    (ihfds : ∀ f, Sound E M H ν Γ (fds₁ f) (fds₂ f)
      ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihrec : ∀ f, Sound E M H ν Γ (recFds₁ f) (recFds₂ f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁
        (Fin.append ps₁ fds₁))) :
    Sound E M H ν Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  intro γ hγ
  have hctorH : H.ctor (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ctor := hX.ctor Head.here
  have hindH : H.ind (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ind := hX.ind Head.here
  simp only [den_ctor, den_ind, hctorH, hindH]
  refine ⟨?_, ?_⟩
  · congr 1
    · funext p; exact (ihps p γ hγ).1
    · funext f; exact (ihfds f γ hγ).1
    · funext f; exact (ihrec f γ hγ).1
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hI₀ := inductiveWF_of_snoc hE₀
  change M.Mem (Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) S s c
      (fun f => den E M H ν Γ (fds₁ f) γ) (fun f => den E M H ν Γ (recFds₁ f) γ))
    (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) S s
      (fun i => den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps₁
        fds₁ i) γ)))
  rw [show (fun i => den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls
      ps₁ fds₁ i) γ) = Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ)
      s c (fun f => den E M H ν Γ (fds₁ f) γ) from
    funext (tgt_eq_of_sound pre hX hE hE₀ hΓ hps hfds γ)]
  have hF := fieldsOK_of_sound pre hX hE hE₀ hΓ hps hfds ihps ihfds hγ
  have hRm := fun f tv htv =>
    recField_mem pre hX hE hE₀ hΓ hps hfds ihps ihfds f (hrec f).left
      (fun γ' hγ' => ⟨rfl, (ihrec f γ' hγ').2⟩) HS hγ tv htv
  generalize hL : I₀.level.eval (fun i => (ls i).eval ν) = L
  cases L with
  | zero =>
    unfold Block.ctorVal
    simp only [hL]
    rw [indVal_zero S hL, M.decode_tyVal, M.mem_zero]
    refine ⟨rfl, ?_⟩
    rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
    refine ⟨IW.sup _ ⟨c, _, hF, rfl⟩ fun b => Classical.choice ?_⟩
    have h := hRm b.1 b.2.1 b.2.2
    unfold Block.indVal at h
    simp only [hL] at h
    rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at h
    exact h.2
  | succ k =>
    have hs : ∀ x, S.Small k (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps₁ p) γ) x) := fun x =>
      small_tree_of_wf S hE₀' hI₀ (HS _) hL _ x
    have hRec : Block.RecOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) S k hs
        s c (fun f => den E M H ν Γ (fds₁ f) γ) (fun f => den E M H ν Γ (recFds₁ f) γ) := by
      intro f tv htv
      have h := hRm f tv htv
      unfold Block.indVal at h
      simp only [hL, dif_pos (hs _)] at h
      rwa [M.decode_tyVal] at h
    unfold Block.ctorVal Block.indVal
    simp only [hL, dif_pos hs, dif_pos (And.intro hF hRec), dif_pos (hs _), M.decode_tyVal]
    exact ⟨_, rfl⟩

end NaturalModel.Struct3.SK
