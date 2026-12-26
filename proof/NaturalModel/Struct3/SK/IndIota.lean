import MetaleanExt.StructSemantics.IndIota
import NaturalModel.Struct3.SK.IndEta

import NaturalModel.Struct3.SK.IndEta
import MetaleanExt.StructSemantics.IndEta

/-!
# Toward the rule `ι`

`den_iotaIH`: the value of the induction hypothesis term of `ι` for a recursive field is `lamLv`
over the telescope of the field in the block of the value of the recursor at the child.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}

namespace Block

open Metalean.StructSemantics.Block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {I : Inductive ζ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {S : SmallModelK M}
  {k : Nat} (hL : I.level.eval us = k + 1) (hs : ∀ x, S.Small k (Tree E M H I us pv x))
include hL hs

open Classical in
/-- The value of the recursor at a tree, block level `k + 1`. -/
theorem recrVal_treeVal (u : Nat) (mv : Fin ι.nsorts → M.Obj)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) (s : Fin ι.nsorts)
    (iv : Fin (ι.nindices s) → M.Obj) (t : Tree E M H I us pv ⟨s, iv⟩) :
    recrVal S ζ E H ι I s us u pv mv mins iv (treeVal E M H I us pv S ⟨s, iv⟩ t) =
      recVal E M H I us pv S u mins ⟨s, iv⟩ t := by
  unfold recrVal treeVal
  simp only [hL, dif_pos hs]
  rw [dif_pos ⟨_, rfl⟩]
  rw [M.toElt_enc, Equiv.apply_symm_apply]

/-- The tree of the value of a constructor at members of the recursive field types, level
`k + 1`. -/
theorem treeVal_child {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    {rv : Fin (ι.ctors s c).nrecFields → M.Obj} (hRec : RecOK E M H I us pv S k hs s c fv rv)
    (f : Fin (ι.ctors s c).nrecFields) (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj)
    (htv : CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele)
      (Fin.append (Fin.append pv fv) tv)) :
    treeVal E M H I us pv S _ ((S.codeKEquiv (hs _)) (M.toElt (hRec f tv htv))) = appChain (rv f) tv := by
  unfold treeVal
  simp only [hL, dif_pos hs]
  rw [Equiv.symm_apply_apply, M.enc_toElt]

open Classical in
/-- The value of the recursor at the value of a constructor, level `k + 1`. -/
theorem recrVal_ctorVal (u : Nat) (mv : Fin ι.nsorts → M.Obj)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fv : Fin (ι.ctors s c).nfields → M.Obj} {rv : Fin (ι.ctors s c).nrecFields → M.Obj}
    (hF : FieldsOK E M H I us pv s c fv) (hRec : RecOK E M H I us pv S k hs s c fv rv) :
    recrVal S ζ E H ι I s us u pv mv mins (tgt E M H I us pv s c fv) (ctorVal E M H I us pv S s c fv rv) =
      recVal E M H I us pv S u mins ⟨s, tgt E M H I us pv s c fv⟩
        (IW.sup _ ⟨c, fv, hF, rfl⟩ fun b => (S.codeKEquiv (hs _)) (M.toElt (hRec b.1 b.2.1 b.2.2))) := by
  have h := recrVal_treeVal (S := S) hL hs u mv mins s (tgt E M H I us pv s c fv)
    (IW.sup _ ⟨c, fv, hF, rfl⟩ fun b => (S.codeKEquiv (hs _)) (M.toElt (hRec b.1 b.2.1 b.2.2)))
  rw [← h]
  congr 1
  unfold ctorVal treeVal
  simp only [hL, dif_pos hs, dif_pos (And.intro hF hRec)]

end Block

section block

variable {S : SmallModelK M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S (recrVal S) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- `lamLv` of a telescope of the block, read in `E`. -/
theorem lamLv_block {n : Nat} {Γ₀ : Ctx ζ₀ ℓ 0 n} (hΓ₀ : E₀[Γ₀] ⊢ ok) {P : Level ℓ → Prop} {k : Nat}
    (Δ : Ctx ζ₀ ℓ n (n + k)) (hΔ : TeleWF E₀ P Γ₀ Δ) (L : Nat) (γ : Fin n → M.Obj)
    (B : (Fin k → M.Obj) → M.Obj) :
    lamLv E M H ν (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) Γ₀))
        (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) Δ)) L γ B =
      lamLv E₀ M H₀ ν Γ₀ Δ L γ B := by
  refine (lamLv_map pre hX hE hE₀ (CtxWF.map (stepE E₀ (.inductive I₀)) hΓ₀) _
    (TeleWF.map (stepE E₀ (.inductive I₀)) hΔ) L γ B).trans ?_
  exact lamLv_map (stepE E₀ (.inductive I₀))
    (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
      (H₀.extends_snoc (sig := .inductive ι) (blockSem S (recrVal S) E₀ H₀ I₀))) hE₀
    (envWF_of_snoc hE₀) hΓ₀ Δ hΔ L γ B

/-- **The value of an induction hypothesis term of `ι`.** -/
theorem den_iotaIH {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    (hallowed : (E.get (Head.here.map pre.sigs)).block.RecAllowed u)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps u t)
    (hmins : ∀ t c', E[Γ] ⊢ mins t c' : (E.get (Head.here.map pre.sigs)).block.caseFnType
      (Head.here.map pre.sigs) ls ps ms t c')
    (hfds : ∀ f, E[Γ] ⊢ fds f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (f : Fin (ι.ctors s c).nrecFields)
    (hr : E[Γ] ⊢ recFds f : (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedType (Head.here.map pre.sigs) ls ps (Fin.append ps fds))
    (γ : Fin n → M.Obj) :
    den E M H ν Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).iotaIH (Head.here.map pre.sigs)
        ls u ps ms mins fds recFds f) γ =
      lamLv E₀ M H₀ (fun i => (ls i).eval ν) (Block.fieldCtx I₀ s c) ((I₀.ctors s c).recursive f).tele
        (u.eval ν) (Fin.append (fun p => den E M H ν Γ (ps p) γ) fun f => den E M H ν Γ (fds f) γ)
        fun tv => recrVal S ζ₀ E₀ H₀ ι I₀ ((ι.ctors s c).recursiveTarget f) (fun i => (ls i).eval ν)
          (u.eval ν) (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
          (fun t c' => den E M H ν Γ (mins t c') γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
            (fun f => den E M H ν Γ (fds f) γ) f tv).2
          (appChain (den E M H ν Γ (recFds f) γ) tv) := by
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
  have htele := ((hB.ctors s c).recursive f).tele
  have htele₀ := ((hI₀.ctors s c).recursive f).tele
  have hctx₀t : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele ++ ((I₀.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele₀ hctx₀
  have hΘt : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
      (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele] ⊢ ok :=
    TeleWF.appendCtxWF htele hΘ
  have hσ : E[Γ] ⊢ Fin.append ps fds ⊣
      ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele){ls} := fun v =>
    Ctor.forall_ordinarySubst (motive := fun e₁ _ T => E[Γ] ⊢ e₁ ≡ e₁ : T) (ps₂ := ps)
      (fds₂ := fds) le_rfl (fun p => hps p) (fun f => hfds f) v
  have hσps : ∀ p, Fin.append ps fds (p.castAdd (ι.ctors s c).nfields) = ps p :=
    fun p => Fin.append_left _ _ p
  have hrec := (hB.ctors s c).recursive f
  have hΓΔ := ((hrec.tele.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hσ).appendCtxWF hΓ
  have his := (hrec.instantiatedIndices hσps · hσ)
  have hpsWk := Inductive.paramsWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls
      (Fin.append ps fds)) hps
  have hind := Defeq.indDF hpsWk his
  have hr' := hr
  rw [RecField.instantiatedType] at hr'
  have hmaj := Ctx.pi_applyBound hΓΔ hr'
  have hmsWk := Inductive.motivesWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls
      (Fin.append ps fds)) hms
  have hminsWk := Inductive.casesWkN
    (Θ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls
      (Fin.append ps fds)) hmins
  have hresult := Inductive.motiveResult_congr (hmsWk _).left (fun i => (his i).left) hmaj.left
  have hbody := Defeq.recrDF hallowed hpsWk hmsWk hminsWk his hmaj hresult
  unfold Ctor.iotaIH RecField.iotaIH
  refine (den_lam_lamLv (Δ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
    f).instantiatedTelescope ls (Fin.append ps fds)) hE hΓΔ hbody.left hresult.left γ).trans ?_
  have hbodyv : (fun tv => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
      f).instantiatedTelescope ls (Fin.append ps fds))
      (.recr (Head.here.map pre.sigs) ((ι.ctors s c).recursiveTarget f) ls u
        (fun i => (ps i).wkN ((ι.ctors s c).recursiveArity f))
        (fun t => (ms t).wkN ((ι.ctors s c).recursiveArity f))
        (fun t c' => (mins t c').wkN ((ι.ctors s c).recursiveArity f))
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
          (Fin.append ps fds))
        ((recFds f).applyBound ((ι.ctors s c).recursiveArity f))) (Fin.append γ tv)) =
      fun tv => recrVal S ζ₀ E₀ H₀ ι I₀ ((ι.ctors s c).recursiveTarget f) (fun i => (ls i).eval ν)
          (u.eval ν) (fun p => den E M H ν Γ (ps p) γ) (fun t => den E M H ν Γ (ms t) γ)
          (fun t c' => den E M H ν Γ (mins t c') γ)
          (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
            (fun f => den E M H ν Γ (fds f) γ) f tv).2
          (appChain (den E M H ν Γ (recFds f) γ) tv) := by
    funext tv
    rw [den_recr, hX.recr Head.here]
    have e1 : (fun p => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps fds)) ((ps p).wkN ((ι.ctors s c).recursiveArity f))
        (Fin.append γ tv)) = fun p => den E M H ν Γ (ps p) γ :=
      funext fun p => den_wkN hE (hps p) γ _ hΓΔ tv
    have e2 : (fun t => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps fds)) ((ms t).wkN ((ι.ctors s c).recursiveArity f))
        (Fin.append γ tv)) = fun t => den E M H ν Γ (ms t) γ :=
      funext fun t => den_wkN hE (hms t) γ _ hΓΔ tv
    have e3 : (fun t c' => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
        f).instantiatedTelescope ls (Fin.append ps fds)) ((mins t c').wkN ((ι.ctors s c).recursiveArity f))
        (Fin.append γ tv)) = fun t c' => den E M H ν Γ (mins t c') γ :=
      funext fun t => funext fun c' => den_wkN hE (hmins t c') γ _ hΓΔ tv
    have e4 : (fun i => den E M H ν (Γ ++ (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive
          f).instantiatedTelescope ls (Fin.append ps fds))
          ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedIndices ls
            (Fin.append ps fds) i) (Fin.append γ tv)) =
        (Block.srcIdx E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) s c
          (fun f => den E M H ν Γ (fds f) γ) f tv).2 := by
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
    have hab := den_applyBound (M := M) (H := H) (ν := ν)
      (Δ := (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedTelescope ls
        (Fin.append ps fds)) hE hΓΔ hind hr' γ tv
    rw [e1, e2, e3, e4, hab]
    rfl
  rw [hbodyv]
  unfold RecField.instantiatedTelescope
  rw [lamLv_substN hE (CtxWF.instLevel ls hΘ) hσ _
    (TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) htele) hΓΔ, appendDen_eq,
    lamLv_instLevel hE ls ν hΘ _ htele]
  rw [block_of_pre pre, ctx_map_eq pre hX hE hE₀]
  change lamLv E M H (Level.eval ν ∘ ls)
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) (I₀.params ++ (I₀.ctors s c).ordinaryTele)))
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ _ _ = _
  rw [lamLv_block pre hX hE hE₀ hctx₀ _ htele₀]
  rfl

end block

end NaturalModel.Struct3.SK
