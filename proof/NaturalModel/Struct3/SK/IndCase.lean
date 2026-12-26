import MetaleanExt.StructSemantics.IndCase
import NaturalModel.Struct3.SK.IndRecrRule

import NaturalModel.Struct3.SK.IndRecrRule
import MetaleanExt.StructSemantics.IndRecrRule
import MetaleanExt.StructSemantics.PiTransport
import MetaleanExt.StructSemantics.TeleGen

/-!
# Toward `CaseRule`: the types of the case telescope of a valid block

`decode_recFieldExpr`: the value of the type of a recursive field of a constructor, read in any
context at field terms, decodes to the semantic type `recFieldTy` of the block (a `piLv` over the
telescope of the field in the environment before the block).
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

/-- `piLv` of a telescope of the block, read in `E`. -/
theorem piLv_block {n : Nat} {Γ₀ : Ctx ζ₀ ℓ 0 n} (hΓ₀ : E₀[Γ₀] ⊢ ok) {P : Level ℓ → Prop} {k : Nat}
    (Δ : Ctx ζ₀ ℓ n (n + k)) (hΔ : TeleWF E₀ P Γ₀ Δ) (L : Nat) (γ : Fin n → M.Obj)
    (C : (Fin k → M.Obj) → M.U L) :
    piLv E M H ν (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) Γ₀))
        (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) Δ)) L γ C =
      piLv E₀ M H₀ ν Γ₀ Δ L γ C := by
  refine (piLv_map pre hX hE hE₀ (CtxWF.map (stepE E₀ (.inductive I₀)) hΓ₀) _
    (TeleWF.map (stepE E₀ (.inductive I₀)) hΔ) L γ C).trans ?_
  exact piLv_map (stepE E₀ (.inductive I₀))
    (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
      (H₀.extends_snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀))) hE₀ (envWF_of_snoc hE₀)
    hΓ₀ Δ hΔ L γ C

/-- **The type of a recursive field**, read in any context at field terms, is the semantic type of
the recursive field of the block. -/
theorem decode_recFieldExpr {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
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
    (f : Fin (ι.ctors s c).nrecFields)
    (hty : ∃ lr, E[Γ] ⊢ ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldExpr
      (Head.here.map pre.sigs) ls ps₁ fds₁ f : .sort lr)
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    M.decode (den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldExpr
        (Head.here.map pre.sigs) ls ps₁ fds₁ f) γ) =
      piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (I₀.level.eval fun i => (ls i).eval ν)
        (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ) fun f => den E M H ν Γ (fds₁ f) γ)
        fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) S
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
            (fun f => den E M H ν Γ (fds₁ f) γ) f tv) := by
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
  obtain ⟨lr, hlr⟩ := hty
  rw [Ctor.recursiveFieldExpr_eq] at hlr ⊢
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
  rw [decode_den_pi hE _ hΓΔ hsemΔ hT hTsem hγ]
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  -- the family of the codomain
  have hC : (fun tv => M.decodeAt (uT.eval ν) (den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps₁ fds₁)) (.ind (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls
        (fun i => (ps₁ i).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          (Fin.append ps₁ fds₁))) (Fin.append γ tv))) =
      fun tv => M.decodeAt (uT.eval ν) (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        (fun p => den E M H ν Γ (ps₁ p) γ) S ((ι.ctors s c).recursiveTarget f)
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ) s c
          (fun f => den E M H ν Γ (fds₁ f) γ) f tv).2) := by
    funext tv
    rw [den_ind, hX.ind Head.here]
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
    rw [hpv, hiv]
    rfl
  rw [hC]
  unfold RecField.instantiatedTelescope
  rw [piLv_substN hE (CtxWF.instLevel ls hΘ) hσ _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ, appendDen_eq,
    piLv_instLevel hE ls ν hΘ _ htele]
  rw [hlev]
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  change piLv E M H (Level.eval ν ∘ ls)
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) (I₀.params ++ (I₀.ctors s c).ordinaryTele)))
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ _ _ = _
  rw [piLv_block pre hX hE hE₀ hctx₀ _ htele₀]
  rfl

/-- **The instantiated type of a recursive field** at a substitution for the fields is the semantic
type of the recursive field of the block. -/
theorem decode_instantiatedType {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : E[Γ] ⊢ σ ⊣ ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
    (hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
        (fun v => den E M H ν Γ (σ v) γ'))
    (f : Fin (ι.ctors s c).nrecFields)
    (hty : ∃ lr, E[Γ] ⊢ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (Head.here.map pre.sigs) ls ps₁ σ : .sort lr)
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) (pv : Fin ι.nparams → M.Obj)
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (hpv : ∀ p, den E M H ν Γ (ps₁ p) γ = pv p)
    (hσγ : (fun v => den E M H ν Γ (σ v) γ) = Fin.append pv fv) :
    M.decode (den E M H ν Γ ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps₁ σ) γ) =
      piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (I₀.level.eval fun i => (ls i).eval ν) (Fin.append pv fv)
        fun tv => Block.treeTy E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv S
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv s c fv f tv) := by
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
  obtain ⟨lr, hlr⟩ := hty
  unfold RecField.instantiatedType at hlr ⊢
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
  have hlev : uT.eval ν = I₀.level.eval (fun i => (ls i).eval ν) := by
    obtain ⟨_, _, _, _, hty⟩ := Defeq.ind_inv hT
    rw [TypeEq.sort_inj hE hΓΔ hty, Level.eval_inst, block_level_of_pre pre]
    rfl
  have hTsem : ∀ δ, CtxVal E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) δ →
      ∃ cc, den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) (.ind (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls
        (fun i => (ps₁ i).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          σ)) δ = M.tyVal ⟨uT.eval ν, cc⟩ := by
    intro δ _
    rw [den_ind, hX.ind Head.here, hlev]
    exact Block.indVal_eq (S := S) fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
  rw [decode_den_pi hE _ hΓΔ hsemΔ hT hTsem hγ]
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  -- the family of the codomain
  have hC : (fun tv => M.decodeAt (uT.eval ν) (den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) (.ind (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls
        (fun i => (ps₁ i).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          σ)) (Fin.append γ tv))) =
      fun tv => M.decodeAt (uT.eval ν) (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
        pv S ((ι.ctors s c).recursiveTarget f)
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv s c fv f tv).2) := by
    funext tv
    rw [den_ind, hX.ind Head.here]
    have hpv : (fun p => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
          ((ps₁ p).wkN ((ι.ctors s c).recursiveArity f)) (Fin.append γ tv)) =
        pv :=
      funext fun p => (den_wkN hE (hps p) γ _ hΓΔ tv).trans (hpv p)
    have hiv : (fun i => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
            σ i) (Fin.append γ tv)) =
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv s c fv f tv).2 := by
      funext i
      have hidx := (((hB.ctors s c).recursive f).indices i)
      have hidx_ls := hidx.instLevel ls
      rw [Ctx.instL_append] at hidx_ls
      unfold RecField.instantiatedIndices RecField.instantiatedTelescope
      rw [den_subst_liftN hE (CtxWF.instLevel ls hΘ) hσ
        (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ hidx_ls γ tv,
        hσγ, ← Ctx.instL_append, den_instLevel M H ls ν hE hΘt hidx]
      rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
      change den E M H (Level.eval ν ∘ ls)
        (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
          (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
          Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele))
        (Expr.map pre.sigs (Expr.map (stepP (sig := .inductive ι))
          (((I₀.ctors s c).recursive f).indices i))) _ = _
      rw [← Ctx.map_append, ← Ctx.map_append]
      exact den_block pre hX hE hE₀ hctx₀t ((((hI₀.ctors s c).recursive f).indices) i) _
    rw [hpv, hiv]
    rfl
  rw [hC]
  unfold RecField.instantiatedTelescope
  rw [piLv_substN hE (CtxWF.instLevel ls hΘ) hσ _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ, hσγ,
    piLv_instLevel hE ls ν hΘ _ htele]
  rw [hlev]
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  change piLv E M H (Level.eval ν ∘ ls)
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) (I₀.params ++ (I₀.ctors s c).ordinaryTele)))
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ _ _ = _
  rw [piLv_block pre hX hE hE₀ hctx₀ _ htele₀]
  rfl

/-- The instantiated type of a recursive field is a type of the level of its typing. -/
theorem instantiatedType_tyVal {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : E[Γ] ⊢ σ ⊣ ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
    (hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
        (fun v => den E M H ν Γ (σ v) γ'))
    (f : Fin (ι.ctors s c).nrecFields)
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {lr : Level ℓ} (hlr : E[Γ] ⊢ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (Head.here.map pre.sigs) ls ps₁ σ : .sort lr) :
    ∀ γ, CtxVal E M H ν Γ γ → ∃ cc, den E M H ν Γ ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedType (Head.here.map pre.sigs) ls ps₁ σ) γ = M.tyVal ⟨lr.eval ν, cc⟩ := by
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
  have hlr' := hlr
  unfold RecField.instantiatedType at hlr hlr' ⊢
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
  have hlev : uT.eval ν = I₀.level.eval (fun i => (ls i).eval ν) := by
    obtain ⟨_, _, _, _, hty⟩ := Defeq.ind_inv hT
    rw [TypeEq.sort_inj hE hΓΔ hty, Level.eval_inst, block_level_of_pre pre]
    rfl
  have hTsem : ∀ δ, CtxVal E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) δ →
      ∃ cc, den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) (.ind (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls
        (fun i => (ps₁ i).wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          σ)) δ = M.tyVal ⟨uT.eval ν, cc⟩ := by
    intro δ _
    rw [den_ind, hX.ind Head.here, hlev]
    exact Block.indVal_eq (S := S) fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
  obtain ⟨u', hu', hsem'⟩ := pi_sem hE _ hΓΔ hsemΔ hT hTsem
  have := level_uniq hE hΓ hu' hlr'
  subst this
  exact hsem'

end block

end NaturalModel.Struct3.SK
