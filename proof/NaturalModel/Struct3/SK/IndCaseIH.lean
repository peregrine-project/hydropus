import MetaleanExt.StructSemantics.IndCaseIH
import NaturalModel.Struct3.SK.IndCaseRec

import NaturalModel.Struct3.SK.IndCaseRec
import MetaleanExt.StructSemantics.IndCaseRec

/-!
# Toward `CaseRule`: the induction hypotheses of the case telescope

`decode_ihType`: the value of the type of an induction hypothesis, read in a context at a
substitution for the fields and a term for the recursive field, decodes to the semantic type of the
induction hypotheses of the block (`ihTy`, a `piLv` of the motive family).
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

/-- **The type of an induction hypothesis** is the semantic type of the induction hypotheses of the
block. -/
theorem decode_ihType {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₁ p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p))
    {ms₁ : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms₁ t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps₁ l t)
    (ihms : ∀ t, Sound E M H ν Γ (ms₁ t) (ms₁ t) ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps₁ l t))
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : E[Γ] ⊢ σ ⊣ ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
    (hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
        (fun v => den E M H ν Γ (σ v) γ'))
    (hσps : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps₁ p)
    (f : Fin (ι.ctors s c).nrecFields) {r : Expr ζ ℓ n}
    (hr : E[Γ] ⊢ r : (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (Head.here.map pre.sigs) ls ps₁ σ)
    (ihr : Sound E M H ν Γ r r ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedType (Head.here.map pre.sigs) ls ps₁ σ))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) (pv : Fin ι.nparams → M.Obj)
    (fv : Fin (ι.ctors s c).nfields → M.Obj) (hpv : ∀ p, den E M H ν Γ (ps₁ p) γ = pv p)
    (hσγ : (fun v => den E M H ν Γ (σ v) γ) = Fin.append pv fv) :
    M.decode (den E M H ν Γ ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).ihType
        ls ms₁ σ r) γ) =
      piLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (l.eval ν) (Fin.append pv fv)
        fun tv => motiveFam (l.eval ν) (fun t => den E M H ν Γ (ms₁ t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv s c fv f tv)
          (appChain (den E M H ν Γ r γ) tv) := by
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
  have hrec := (hB.ctors s c).recursive f
  have hΓΔ : E[Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedTelescope ls σ] ⊢ ok :=
    ((hrec.tele.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ).appendCtxWF hΓ
  have his := (hrec.instantiatedIndices hσps · hσ)
  have hpsWk := Inductive.paramsWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls σ) hps
  have hmsWk := Inductive.motivesWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls σ) hms
  have hind := Defeq.indDF hpsWk his
  have hmaj := Ctx.pi_applyBound hΓΔ hr
  have hres := Inductive.motiveResult_congr
    (hmsWk _).left (fun i => (his i).left) hmaj.left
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
  have hsemΔ := semTele_substN hE (CtxWF.instLevel ls hΘ) hσ hσval _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ
    (semTele_instLevel hE ls ν hΘ htele hsemE)
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  -- the indices of the child, at any valuation
  have hiv : ∀ (γ' : Fin n → M.Obj) (pv' : Fin ι.nparams → M.Obj)
      (fv' : Fin (ι.ctors s c).nfields → M.Obj),
      (fun v => den E M H ν Γ (σ v) γ') = Fin.append pv' fv' → ∀ tv,
      (fun i => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
            σ i) (Fin.append γ' tv)) =
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv' s c fv' f tv).2 := by
    intro γ' pv' fv' hσγ' tv
    funext i
    have hidx := (((hB.ctors s c).recursive f).indices i)
    have hidx_ls := hidx.instLevel ls
    rw [Ctx.instL_append] at hidx_ls
    unfold RecField.instantiatedIndices RecField.instantiatedTelescope
    rw [den_subst_liftN hE (CtxWF.instLevel ls hΘ) hσ
      (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ hidx_ls γ' tv,
      hσγ', ← Ctx.instL_append, den_instLevel M H ls ν hE hΘt hidx]
    rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
    change den E M H (Level.eval ν ∘ ls)
      (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
        (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
        Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele))
      (Expr.map pre.sigs (Expr.map (stepP (sig := .inductive ι))
        (((I₀.ctors s c).recursive f).indices i))) _ = _
    rw [← Ctx.map_append, ← Ctx.map_append]
    exact den_block pre hX hE hE₀ hctx₀t ((((hI₀.ctors s c).recursive f).indices) i) _
  -- the value of the codomain
  have hT : ∀ (γ' : Fin n → M.Obj) (pv' : Fin ι.nparams → M.Obj)
      (fv' : Fin (ι.ctors s c).nfields → M.Obj),
      (∀ p, den E M H ν Γ (ps₁ p) γ' = pv' p) →
      (fun v => den E M H ν Γ (σ v) γ') = Fin.append pv' fv' → ∀ tv,
      den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
        (Inductive.motiveResult ((ms₁ ((ι.ctors s c).recursiveTarget f)).wkN
          ((ι.ctors s c).recursiveArity f))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls σ)
          (r.applyBound ((ι.ctors s c).recursiveArity f))) (Fin.append γ' tv) =
      M.app (appChain (den E M H ν Γ (ms₁ ((ι.ctors s c).recursiveTarget f)) γ')
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv' s c fv' f tv).2)
        (appChain (den E M H ν Γ r γ') tv) := by
    intro γ' pv' fv' _ hσγ' tv
    unfold Inductive.motiveResult
    rw [den_app, den_apps, den_wkN hE (hms _) γ' _ hΓΔ tv, hiv γ' pv' fv' hσγ' tv,
      den_applyBound hE _ hΓΔ hind hr γ' tv]
    rfl
  have hTsem : ∀ δ, CtxVal E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) δ →
      ∃ cc, den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ)
        (Inductive.motiveResult ((ms₁ ((ι.ctors s c).recursiveTarget f)).wkN
          ((ι.ctors s c).recursiveArity f))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls σ)
          (r.applyBound ((ι.ctors s c).recursiveArity f))) δ = M.tyVal ⟨l.eval ν, cc⟩ := by
    intro δ hδ
    rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
    generalize (fun i => δ (Fin.castAdd _ i)) = γ' at hδ ⊢
    generalize (fun i => δ (Fin.natAdd _ i)) = tv at hδ ⊢
    have hγ' := ctxVal_append_left _ _ _ hδ
    have hσγ' : (fun v => den E M H ν Γ (σ v) γ') = Fin.append (fun p => den E M H ν Γ (ps₁ p) γ')
        (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') := by
      funext v
      cases v using Fin.addCases with
      | left p => rw [Fin.append_left, hσps]
      | right i => rw [Fin.append_right]
    rw [hT γ' _ _ (fun _ => rfl) hσγ' tv]
    -- the valuation of the block telescope
    have hblock : CtxVal E₀ M H₀ (fun i => (ls i).eval ν)
        (I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele)
        (Fin.append (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ')
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ')) tv) := by
      have h := (ctxVal_substN hE (CtxWF.instLevel ls hΘ) hσ hγ' (hσval γ' hγ') _
        (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ tv).1 hδ
      rw [hσγ', ← Ctx.instL_append, ctxVal_instLevel hE ls ν hΘt, block_of_pre pre,
        ctx_map_eq pre hX hE hE₀] at h
      change CtxVal E M H (Level.eval ν ∘ ls)
        (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
          (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
          Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ at h
      rw [← Ctx.map_append, ← Ctx.map_append] at h
      exact (ctxVal_block pre hX hE hE₀ hctx₀t _).1 h
    have hidx := Block.srcIdx_idxOK hE₀' hI₀ (HS _) _ f tv hblock
    -- the major premise is a member of the type former
    have hrm := (ihr γ' hγ').2
    rw [decode_instantiatedType pre hX hE hE₀ hΓ hps hσ hσval f ⟨_, Defeq.regular hr |>.choose_spec⟩
      HS hγ' _ _ (fun _ => rfl) hσγ'] at hrm
    have ho := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f)
      (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f) hrm tv hblock
    have ho' : M.Mem (appChain (den E M H ν Γ r γ') tv) (M.decode (Block.indVal E₀ M H₀ I₀
        (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).1
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).2)) := by
      obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := S)
        (s := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).1)
        (iv := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).2)
        (I := I₀) (E := E₀) (H := H₀) (us := fun i => (ls i).eval ν)
        (pv := fun p => den E M H ν Γ (ps₁ p) γ')
        fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
      unfold Block.treeTy at ho
      rw [hcc, M.decodeAt_tyVal'] at ho
      rw [hcc, M.decode_tyVal]
      exact ho
    exact motive_app_tyVal pre hX hE hE₀ HS hΓ hps ihps (hms _) (ihms _) hγ' hidx ho'
  unfold RecField.ihType
  rw [decode_den_pi hE _ hΓΔ hsemΔ hres hTsem hγ]
  have hC : (fun tv => M.decodeAt (l.eval ν) (den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ)
        (Inductive.motiveResult ((ms₁ ((ι.ctors s c).recursiveTarget f)).wkN
          ((ι.ctors s c).recursiveArity f))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls σ)
          (r.applyBound ((ι.ctors s c).recursiveArity f))) (Fin.append γ tv))) =
      fun tv => motiveFam (l.eval ν) (fun t => den E M H ν Γ (ms₁ t) γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv s c fv f tv)
          (appChain (den E M H ν Γ r γ) tv) := by
    funext tv
    rw [hT γ pv fv hpv hσγ tv]
    rfl
  rw [hC]
  unfold RecField.instantiatedTelescope
  rw [piLv_substN hE (CtxWF.instLevel ls hΘ) hσ _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ, hσγ,
    piLv_instLevel hE ls ν hΘ _ htele]
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  change piLv E M H (Level.eval ν ∘ ls)
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) (I₀.params ++ (I₀.ctors s c).ordinaryTele)))
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ _ _ = _
  rw [piLv_block pre hX hE hE₀ hctx₀ _ htele₀]
  rfl


/-- The type of an induction hypothesis is a type of the level of its typing. -/
theorem ihType_tyVal {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps₁ : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps₁ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (ihps : ∀ p, Sound E M H ν Γ (ps₁ p) (ps₁ p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p))
    {ms₁ : Fin ι.nsorts → Expr ζ ℓ n}
    (hms : ∀ t, E[Γ] ⊢ ms₁ t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps₁ l t)
    (ihms : ∀ t, Sound E M H ν Γ (ms₁ t) (ms₁ t) ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps₁ l t))
    {σ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) n}
    (hσ : E[Γ] ⊢ σ ⊣ ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
    (hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν (((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls})
        (fun v => den E M H ν Γ (σ v) γ'))
    (hσps : ∀ p, σ (p.castAdd (ι.ctors s c).nfields) = ps₁ p)
    (f : Fin (ι.ctors s c).nrecFields) {r : Expr ζ ℓ n}
    (hr : E[Γ] ⊢ r : (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (Head.here.map pre.sigs) ls ps₁ σ)
    (ihr : Sound E M H ν Γ r r ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedType (Head.here.map pre.sigs) ls ps₁ σ))
    (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {lr : Level ℓ} (hlr : E[Γ] ⊢ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).ihType
        ls ms₁ σ r : .sort lr) :
    ∀ γ, CtxVal E M H ν Γ γ → ∃ cc, den E M H ν Γ ((((E.get (Head.here.map pre.sigs)).block.ctors s
      c).recursive f).ihType ls ms₁ σ r) γ = M.tyVal ⟨lr.eval ν, cc⟩ := by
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
  have hrec := (hB.ctors s c).recursive f
  have hΓΔ : E[Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedTelescope ls σ] ⊢ ok :=
    ((hrec.tele.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ).appendCtxWF hΓ
  have his := (hrec.instantiatedIndices hσps · hσ)
  have hpsWk := Inductive.paramsWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls σ) hps
  have hmsWk := Inductive.motivesWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls σ) hms
  have hind := Defeq.indDF hpsWk his
  have hmaj := Ctx.pi_applyBound hΓΔ hr
  have hres := Inductive.motiveResult_congr
    (hmsWk _).left (fun i => (his i).left) hmaj.left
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
  have hsemΔ := semTele_substN hE (CtxWF.instLevel ls hΘ) hσ hσval _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ
    (semTele_instLevel hE ls ν hΘ htele hsemE)
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  -- the indices of the child, at any valuation
  have hiv : ∀ (γ' : Fin n → M.Obj) (pv' : Fin ι.nparams → M.Obj)
      (fv' : Fin (ι.ctors s c).nfields → M.Obj),
      (fun v => den E M H ν Γ (σ v) γ') = Fin.append pv' fv' → ∀ tv,
      (fun i => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
            σ i) (Fin.append γ' tv)) =
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv' s c fv' f tv).2 := by
    intro γ' pv' fv' hσγ' tv
    funext i
    have hidx := (((hB.ctors s c).recursive f).indices i)
    have hidx_ls := hidx.instLevel ls
    rw [Ctx.instL_append] at hidx_ls
    unfold RecField.instantiatedIndices RecField.instantiatedTelescope
    rw [den_subst_liftN hE (CtxWF.instLevel ls hΘ) hσ
      (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ hidx_ls γ' tv,
      hσγ', ← Ctx.instL_append, den_instLevel M H ls ν hE hΘt hidx]
    rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
    change den E M H (Level.eval ν ∘ ls)
      (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
        (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
        Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele))
      (Expr.map pre.sigs (Expr.map (stepP (sig := .inductive ι))
        (((I₀.ctors s c).recursive f).indices i))) _ = _
    rw [← Ctx.map_append, ← Ctx.map_append]
    exact den_block pre hX hE hE₀ hctx₀t ((((hI₀.ctors s c).recursive f).indices) i) _
  -- the value of the codomain
  have hT : ∀ (γ' : Fin n → M.Obj) (pv' : Fin ι.nparams → M.Obj)
      (fv' : Fin (ι.ctors s c).nfields → M.Obj),
      (∀ p, den E M H ν Γ (ps₁ p) γ' = pv' p) →
      (fun v => den E M H ν Γ (σ v) γ') = Fin.append pv' fv' → ∀ tv,
      den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls σ)
        (Inductive.motiveResult ((ms₁ ((ι.ctors s c).recursiveTarget f)).wkN
          ((ι.ctors s c).recursiveArity f))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls σ)
          (r.applyBound ((ι.ctors s c).recursiveArity f))) (Fin.append γ' tv) =
      M.app (appChain (den E M H ν Γ (ms₁ ((ι.ctors s c).recursiveTarget f)) γ')
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) pv' s c fv' f tv).2)
        (appChain (den E M H ν Γ r γ') tv) := by
    intro γ' pv' fv' _ hσγ' tv
    unfold Inductive.motiveResult
    rw [den_app, den_apps, den_wkN hE (hms _) γ' _ hΓΔ tv, hiv γ' pv' fv' hσγ' tv,
      den_applyBound hE _ hΓΔ hind hr γ' tv]
    rfl
  have hTsem : ∀ δ, CtxVal E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ) δ →
      ∃ cc, den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls σ)
        (Inductive.motiveResult ((ms₁ ((ι.ctors s c).recursiveTarget f)).wkN
          ((ι.ctors s c).recursiveArity f))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls σ)
          (r.applyBound ((ι.ctors s c).recursiveArity f))) δ = M.tyVal ⟨l.eval ν, cc⟩ := by
    intro δ hδ
    rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
    generalize (fun i => δ (Fin.castAdd _ i)) = γ' at hδ ⊢
    generalize (fun i => δ (Fin.natAdd _ i)) = tv at hδ ⊢
    have hγ' := ctxVal_append_left _ _ _ hδ
    have hσγ' : (fun v => den E M H ν Γ (σ v) γ') = Fin.append (fun p => den E M H ν Γ (ps₁ p) γ')
        (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') := by
      funext v
      cases v using Fin.addCases with
      | left p => rw [Fin.append_left, hσps]
      | right i => rw [Fin.append_right]
    rw [hT γ' _ _ (fun _ => rfl) hσγ' tv]
    -- the valuation of the block telescope
    have hblock : CtxVal E₀ M H₀ (fun i => (ls i).eval ν)
        (I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele)
        (Fin.append (Fin.append (fun p => den E M H ν Γ (ps₁ p) γ')
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ')) tv) := by
      have h := (ctxVal_substN hE (CtxWF.instLevel ls hΘ) hσ hγ' (hσval γ' hγ') _
        (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ tv).1 hδ
      rw [hσγ', ← Ctx.instL_append, ctxVal_instLevel hE ls ν hΘt, block_of_pre pre,
        ctx_map_eq pre hX hE hE₀] at h
      change CtxVal E M H (Level.eval ν ∘ ls)
        (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
          (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
          Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ at h
      rw [← Ctx.map_append, ← Ctx.map_append] at h
      exact (ctxVal_block pre hX hE hE₀ hctx₀t _).1 h
    have hidx := Block.srcIdx_idxOK hE₀' hI₀ (HS _) _ f tv hblock
    -- the major premise is a member of the type former
    have hrm := (ihr γ' hγ').2
    rw [decode_instantiatedType pre hX hE hE₀ hΓ hps hσ hσval f ⟨_, Defeq.regular hr |>.choose_spec⟩
      HS hγ' _ _ (fun _ => rfl) hσγ'] at hrm
    have ho := mem_appChain_piLv hE₀' _ (Block.fieldTele_ok hI₀ s c f)
      (Block.fieldTele_sem hE₀' hI₀ (HS _) s c f) hrm tv hblock
    have ho' : M.Mem (appChain (den E M H ν Γ r γ') tv) (M.decode (Block.indVal E₀ M H₀ I₀
        (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') S
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).1
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).2)) := by
      obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := S)
        (s := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).1)
        (iv := (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps₁ p) γ') s c
          (fun i => den E M H ν Γ (σ (Fin.natAdd _ i)) γ') f tv).2)
        (I := I₀) (E := E₀) (H := H₀) (us := fun i => (ls i).eval ν)
        (pv := fun p => den E M H ν Γ (ps₁ p) γ')
        fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
      unfold Block.treeTy at ho
      rw [hcc, M.decodeAt_tyVal'] at ho
      rw [hcc, M.decode_tyVal]
      exact ho
    exact motive_app_tyVal pre hX hE hE₀ HS hΓ hps ihps (hms _) (ihms _) hγ' hidx ho'
  unfold RecField.ihType at hlr ⊢
  obtain ⟨u', hu', hsem'⟩ := pi_sem hE _ hΓΔ hsemΔ hres hTsem
  have := level_uniq hE hΓ hu' hlr
  subst this
  exact hsem'

end block

end NaturalModel.Struct3.SK
