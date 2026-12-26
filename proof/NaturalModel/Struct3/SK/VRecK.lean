import NaturalModel.Struct3.SK.VRec

/-!
# The recursor of `V` realised

Typings under the binders of the minor premise of `step`, the claim along trees (the unfolded λ□
fixpoint applied to a realizer of a tree realises the value of the recursor at the tree, at the
motive applied to the tree's index and value), and `real_recrV`.
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηV : Head ζ (.inductive vSig)}
  (hv : (E.get ηV).block = vBlock ηB) (hb : (E.get ηB).block = bBlock)

/-- The motive type `(b : B) → V b → Sort l`. -/
abbrev motTyV (ηB : Head ζ (.inductive bSig)) (ηV : Head ζ (.inductive vSig)) {n : Nat}
    (l : Level 0) : Expr ζ 0 n :=
  .forallE (mB ηB) (.forallE (.ind ηV 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]) (.sort l))

theorem motTyV_wk {n : Nat} (l : Level 0) :
    (motTyV ηB ηV l : Expr ζ 0 n).wk = motTyV ηB ηV l := by
  simp [motTyV, Expr.wk, Expr.wkFrom, Expr.rename, mB, funext_iff, Fin.forall_fin_one]

include hv hb in
/-- A motive applied to an index. -/
theorem motApp_typed {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {m b : Expr ζ 0 n} {l : Level 0}
    (hm : E[Δ] ⊢ m : motTyV ηB ηV l) (hbv : E[Δ] ⊢ b : mB ηB) :
    E[Δ] ⊢ .app m b : .forallE (mV ηV b) (.sort l) := by
  have hBt : E[Δ] ⊢ mB ηB : .sort (.succ .zero) := indB_typed hb
  have hVt : E[Δ.snoc (mB ηB)] ⊢ (.forallE (.ind ηV 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)])
      (.sort l) : Expr ζ 0 (n + 1)) : .sort (.imax (.succ .zero) l.succ) := by
    have hv0 : E[Δ.snoc (mB ηB)] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mB ηB := by
      refine EraseProof.Test.NV1.var_of_get (hΔ.snoc ⟨_, hBt⟩) (Fin.last n) ?_
      simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
    have hI := indV_typed hv hv0
    exact .forallEDF hI .sortDF .sortDF
  have hinst : (Expr.forallE (.ind ηV 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]) (.sort l) :
      Expr ζ 0 (n + 1)).inst b = .forallE (mV ηV b) (.sort l) := by
    simp [Expr.inst, Expr.subst, mV, funext_iff, Fin.forall_fin_one]
  have h := Defeq.appDF hBt hVt hm hbv
    (by rw [hinst]; exact .forallEDF (indV_typed hv hbv) .sortDF .sortDF)
  rw [hinst] at h
  exact h

/-! ## Typings under the binders of the minor of `step` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hm : E[Γ] ⊢ m : motTyV ηB ηV l)
include hv hb hΓ hm

abbrev ΓV1 (ηB : Head ζ (.inductive bSig)) (ηV : Head ζ (.inductive vSig)) (Γ : Ctx ζ 0 0 n) :
    Ctx ζ 0 0 (n + 1) := Γ.snoc (mV ηV (mF ηB))
abbrev ihV (ηB : Head ζ (.inductive bSig)) (m : Expr ζ 0 n) : Expr ζ 0 (n + 1) :=
  .app (.app m.wk (mF ηB)) (.var (Fin.last n))
abbrev ΓV2 (ηB : Head ζ (.inductive bSig)) (ηV : Head ζ (.inductive vSig)) (Γ : Ctx ζ 0 0 n)
    (m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 2) := (ΓV1 ηB ηV Γ).snoc (ihV ηB m)
abbrev codV (ηB : Head ζ (.inductive bSig)) (ηV : Head ζ (.inductive vSig)) (m : Expr ζ 0 n) :
    Expr ζ 0 (n + 2) :=
  .app (.app m.wk.wk (mT ηB)) (mStep ηV (.var (Fin.castSucc (Fin.last n))))

omit hm in
theorem hVF : E[Γ] ⊢ mV ηV (mF ηB) : .sort (.succ .zero) :=
  indV_typed hv (ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0) hb)

omit hm in
theorem hΓV1 : E[ΓV1 ηB ηV Γ] ⊢ ok := hΓ.snoc ⟨_, hVF hv hb hΓ⟩

theorem ihV_typed : E[ΓV1 ηB ηV Γ] ⊢ ihV ηB m : .sort l := by
  have hm1 : E[ΓV1 ηB ηV Γ] ⊢ m.wk : motTyV ηB ηV l := by
    have h := hm.wk (mV ηV (mF ηB))
    rwa [motTyV_wk] at h
  have hFt : E[ΓV1 ηB ηV Γ] ⊢ (mF ηB : Expr ζ 0 (n + 1)) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h1 := motApp_typed hv hb (hΓV1 hv hb hΓ) hm1 hFt
  have hvar : E[ΓV1 ηB ηV Γ] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mV ηV (mF ηB) := by
    refine EraseProof.Test.NV1.var_of_get (hΓV1 hv hb hΓ) (Fin.last n) ?_
    simp [Ctx.get, mV, mF, Expr.wk, Expr.wkFrom, funext_iff, Fin.forall_fin_one]
  have h := Defeq.appDF (hVF hv hb (hΓV1 hv hb hΓ)) .sortDF h1 hvar
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem hΓV2 : E[ΓV2 ηB ηV Γ m] ⊢ ok := (hΓV1 hv hb hΓ).snoc ⟨_, ihV_typed hv hb hΓ hm⟩

theorem codV_typed : E[ΓV2 ηB ηV Γ m] ⊢ codV ηB ηV m : .sort l := by
  have hm2 : E[ΓV2 ηB ηV Γ m] ⊢ m.wk.wk : motTyV ηB ηV l := by
    have h := (hm.wk (mV ηV (mF ηB))).wk (ihV ηB m)
    rwa [motTyV_wk, motTyV_wk] at h
  have hTt : E[ΓV2 ηB ηV Γ m] ⊢ (mT ηB : Expr ζ 0 (n + 2)) : mB ηB :=
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h1 := motApp_typed hv hb (hΓV2 hv hb hΓ hm) hm2 hTt
  have hvar : E[ΓV2 ηB ηV Γ m] ⊢ (.var (Fin.castSucc (Fin.last n)) : Expr ζ 0 (n + 2)) :
      mV ηV (mF ηB) := by
    refine EraseProof.Test.NV1.var_of_get (hΓV2 hv hb hΓ hm) _ ?_
    simp [Ctx.get, mV, mF, Expr.wk, Expr.wkFrom, funext_iff, Fin.forall_fin_one]
  have hs := step_typed hv hb hvar
  have h := Defeq.appDF (indV_typed hv hTt) .sortDF h1 hs
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem piV2_typed : E[ΓV1 ηB ηV Γ] ⊢ .forallE (ihV ηB m) (codV ηB ηV m) : .sort (.imax l l) :=
  .forallEDF (ihV_typed hv hb hΓ hm) (codV_typed hv hb hΓ hm) (codV_typed hv hb hΓ hm)

theorem piV1_typed : E[Γ] ⊢ .forallE (mV ηV (mF ηB)) (.forallE (ihV ηB m) (codV ηB ηV m)) :
    .sort (.imax (.succ .zero) (.imax l l)) :=
  .forallEDF (hVF hv hb hΓ) (piV2_typed hv hb hΓ hm) (piV2_typed hv hb hΓ hm)

end Typings


/-! ## Helpers -/

section TreeV

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

theorem treeVal_eqV {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηB₀ : Head ζ₀ (.inductive bSig)}
    {W : TreeRelK (MR hm hi ρV) LBTerm}
    (hsA : ∀ us pv x, (SKV hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρV).Obj} {x : IdxSet (MR hm hi ρV) vSig}
    (t : Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x) :
    Block.treeVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) x t =
      (MR hm hi ρV).enc ⟨1, (SKV hm hi W).codeK (hsA us pv x)⟩
        (((SKV hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_v]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end TreeV

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}
  (hsA : ∀ us pv x, (SKV hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρV) H₀ us)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vBlock ηB₀) us pv xi t v ↔ RVt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ)
  (htgt1 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 1 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : motTyV ηB ηV l)
  {γ : Fin n → (MR hm hi ρV).Obj} (hγ : CtxVal E (MR hm hi ρV) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (vSig.nctors s) → (MR hm hi ρV).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρV zv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode
    (den E (MR hm hi ρV) H ν0 Γ (.app (.app m (mF ηB)) (mBase ηV)) γ)) (minsv 0 0) zv)
  (hS : Val ρV sv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
    (.forallE (mV ηV (mF ηB)) (.forallE (ihV ηB m) (codV ηB ηV m))) γ)) (minsv 0 1) sv)
include hsA hE₀ hb₀ HS₀ hWV' hE HS hv hb hHc hHi htgt0 htgt1 hΓ hl0 hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `V` along trees**: the unfolded λ□ fixpoint applied to a realizer of a tree
realises the value of the recursor at the tree, at the motive applied to the index and the tree. -/
theorem rec_claimV :
    ∀ {x : IdxSet (MR hm hi ρV) vSig}
      (t : Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 x) (v : LBTerm),
      RVt hm hi t v →
        CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode ((MR hm hi ρV).app
          ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ) (x.2 0))
          (Block.treeVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W)
            (l.eval ν0) minsv x t))
          (.app (fnV zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (vBlock (ζ := ζ₀) ηB₀) := vBlock_wf hb₀
  have hS0 : ∀ k, (vBlock (ζ := ζ₀) ηB₀).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKV hm hi W).Small k (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_v] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKV hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    have hidx := hfv.2
    intro v hvr
    rcases c with _ | _ | c
    · -- `base`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hi0 : iv 0 = den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ :=
        (congrFun hidx 0).symm.trans (congrFun (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0) 0)
      have hL := htv.trans (show _ = den E (MR hm hi ρV) H ν0 Γ (mBase ηV) γ by
        rw [mBase, den_ctor, hHc]
        congr 1 <;> funext i <;> exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, den_app, ← hL, ← hi0] at hZ2
      obtain rfl : v = .construct iidV 0 List.nil := hvr.2.1 rfl
      have hev := ev_fnV_base hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `step`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hi1 : iv 0 = den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ :=
        (congrFun hidx 0).symm.trans (congrFun (htgt1 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0) 0)
      obtain ⟨w, rfl, hw⟩ := hvr.2.2 (by simp)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi ρV) H₀ Fin.elim0 (Block.fieldCtx (vBlock ηB₀) 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (vSig.nparams + (vSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (vSig.nparams + (vSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (Fin.append (Fin.elim0 : Fin 0 → (MR hm hi ρV).Obj) Fin.elim0)
            (Fin.elim0 : Fin 0 → (MR hm hi ρV).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by simp at hf; omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKV hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
          (SKV hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
            (SKV hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
          (SKV hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
            (SKV hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hvw := rvt_val hm hi _ (hw ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hsrc : (Block.src E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 0 =
          den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ := by
        rw [show den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ =
          (fun _ : Fin 1 => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ) 0 from rfl,
          ← htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0]
        simp only [Block.src, Block.tgt, vBlock, mF, den_ctor]
        congr 1 <;> funext j <;> exact j.elim0
      have hiv : (fun _ => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ) = (Block.src E₀ (MR hm hi ρV) H₀
          (vBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 := by
        funext i; fin_cases i; exact hsrc.symm
      have hrT : (SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H ν0 Γ (mV ηV (mF ηB)) γ)) T w := by
        rw [decode_V hm hi hsA hHi (mF ηB) γ hiv, hT, treeVal_eqV hm hi hsA]
        exact (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWV' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hw _)))
      have hγ1 : CtxVal E (MR hm hi ρV) H ν0 (ΓV1 ηB ηV Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ T) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρV).relO_mem hrT⟩
      have hdF : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k} {δ : Fin k → (MR hm hi ρV).Obj},
          den E (MR hm hi ρV) H ν0 Δ (mF ηB) δ = den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ := by
        intro k Δ δ
        simp only [mF, den_ctor]
        congr 1 <;> funext j <;> exact j.elim0
      have hdT : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k} {δ : Fin k → (MR hm hi ρV).Obj},
          den E (MR hm hi ρV) H ν0 Δ (mT ηB) δ = den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ := by
        intro k Δ δ
        simp only [mT, den_ctor]
        congr 1 <;> funext j <;> exact j.elim0
      have hdI : den E (MR hm hi ρV) H ν0 (ΓV1 ηB ηV Γ) (ihV ηB m)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ T) =
          (MR hm hi ρV).app ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ)
            (den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ)) T := by
        simp only [ihV, den_app]
        rw [den_wk hE hΓ (s := mV ηV (mF ηB)) ⟨_, hVF hv hb hΓ⟩ hmt, hdF, den_var]
        congr 1
        exact Fin.snoc_last (α := fun _ => (MR hm hi ρV).Obj) _ _
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ w (hw _)
      rw [hsrc] at CI
      have CI' := compR_fwd (fun r hr => ev_fixV_app hzc hsc (.atom rfl) hvw.1.1 hr) CI
      have hl1 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρV) hE HS hΓ (hVF hv hb hΓ) (piV2_typed hv hb hΓ hmt)
        hl1 hγ hS.2 hvw hrT
      have D2 : CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H ν0 (ΓV2 ηB ηV Γ m) (codV ηB ηV m)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ T) IH)))
          ((MR hm hi ρV).app ((MR hm hi ρV).app (minsv 0 ⟨0 + 1, hc⟩) T) IH))
          (.app (.app sv w) (.app (fixV zv sv) w)) := by
        refine compR_app ρV C1.1 CI'.1 (fun wf wI hwf hwI => ?_)
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        refine comp_app_val (S := SR hm hi ρV) hE HS (hΓV1 hv hb hΓ) (ihV_typed hv hb hΓ hmt)
          (codV_typed hv hb hΓ hmt) hl0 hγ1 hrf hvI ?_
        rw [hdI, hT, hIH]
        exact hrI
      have hdC : den E (MR hm hi ρV) H ν0 (ΓV2 ηB ηV Γ m) (codV ηB ηV m)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ T) IH) =
          (MR hm hi ρV).app ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ)
            (den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ))
            (Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) 0
              ⟨0 + 1, hc⟩ Fin.elim0
              (Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0
                (SKV hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch)) := by
        simp only [codV, den_app, mStep, den_ctor]
        rw [den_wk hE (hΓV1 hv hb hΓ) (s := ihV ηB m) ⟨_, ihV_typed hv hb hΓ hmt⟩
            (hmt.wk (mV ηV (mF ηB))),
          den_wk hE hΓ (s := mV ηV (mF ηB)) ⟨_, hVF hv hb hΓ⟩ hmt, hHc]
        congr 1
        · congr 1
          exact hdT
        · congr 1
          · funext j; exact j.elim0
          · funext j; exact j.elim0
          · funext j; exact j.elim0
          · funext j
            fin_cases j
            simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun r hr => ev_fnV_step hzc hsc hvw.1 hvw.2 hr) ?_
      refine compR_mono ρV (fun r' hr' => ?_) D2
      rw [hdC] at hr'
      rw [htv, show (⟨0, iv⟩ : IdxSet (MR hm hi ρV) vSig).2 0 = _ from hi1]
      erw [Block.recVal_sup]
      exact hr'
    · exact absurd hc (by simp)

end Claim

/-! ## The recursor node -/

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}
  (hsA : ∀ us pv x, (SKV hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρV) H₀ us)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vBlock ηB₀) us pv xi t v ↔ RVt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv (SKV hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mF ηB) γ)
  (htgt1 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) us pv 0 1 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mT ηB) γ)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηV 0 us u pv mv mins iv maj =
    recrVal (SKV hm hi W) ζ₀ E₀ H₀ vSig (vBlock ηB₀) 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηV s ms m = mkApps recHV (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ hb₀ HS₀ hWV' hE HS hv hb hHc hHi htgt0 htgt1 hHr hEpr in
/-- **The recursor of `V` is realised by the canonical λ□ fixpoint**, at every index. The node may
have arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrV {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin vSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin vSig.nparams → Expr ζ 0 n} {ms : Fin vSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin vSig.nsorts) → Fin (vSig.nctors s) → Expr ζ 0 n}
    {is : Fin (vSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηV).block.motiveType ηV ls ps l s)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηV s ls l ps' ms' mins' is' maj' ≡ .recr ηV s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηV).block.caseFnType ηV ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηV s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηV).block.caseFnType ηV ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρV) Ep (canonPf E) Γ maj' (.ind ηV s ls ps is)) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (.recr ηV s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl0
  have hp : canonPf E Γ (.recr ηV s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl0
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain ⟨b, rfl⟩ : ∃ b, is = ![b] := ⟨is 0, funext fun i => by fin_cases i; rfl⟩
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, hEpr]
  change Comp (SR hm hi ρV) _ _ (substl σ (.app (.app (.app recHV (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
      (.ind ηV 0 Fin.elim0 Fin.elim0 ![b]) γ) =
      ⟨1, (SKV hm hi W).codeK (hsA Fin.elim0 Fin.elim0
        ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)⟩ :=
    decode_V hm hi hsA hHi b γ rfl
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKV hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
    ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)) y with ht
  have hyt : (MR hm hi ρV).enc _ y =
      (MR hm hi ρV).enc ⟨1, (SKV hm hi W).codeK (hsA Fin.elim0 Fin.elim0
        ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)⟩
        (((SKV hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
          ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RVt hm hi t w := (hWV' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : motTyV ηB ηV l := by
    have h := hms 0; rw [motiveType_V hv] at h; exact h
  have hZ : Val ρV zv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode
      (den E (MR hm hi ρV) H ν0 Γ (.app (.app (ms 0) (mF ηB)) (mBase ηV)) γ))
      (den E (MR hm hi ρV) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_baseV hv, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρV sv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
      (.forallE (mV ηV (mF ηB)) (.forallE (ihV ηB (ms 0)) (codV ηB ηV (ms 0)))) γ))
      (den E (MR hm hi ρV) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_stepV hv, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimV hv hb hm hi hsA hE₀ hb₀ HS₀ hWV' hE HS hHc hHi htgt0 htgt1 hΓ hl0 hmt hγ
    (minsv := fun s c => den E (MR hm hi ρV) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixV_app hZv.2 hSv.2 (ev_headV hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hvv : den E (MR hm hi ρV) H ν0 Γ (.recr ηV 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρV) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqV hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρV) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    have e3 : (fun i => den E (MR hm hi ρV) H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) =
      fun _ => den E (MR hm hi ρV) H ν0 Γ b γ := funext fun i => by fin_cases i; rfl
    simp only [e1, e2, e3]
    exact Block.recrVal_treeVal (level_v Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
      (Inductive.motiveResult (ms 0) ![b] maj) γ) =
      (MR hm hi ρV).decode ((MR hm hi ρV).app ((MR hm hi ρV).app
        (den E (MR hm hi ρV) H ν0 Γ (ms 0) γ) (den E (MR hm hi ρV) H ν0 Γ b γ))
        (Block.treeVal E₀ (MR hm hi ρV) H₀ (vBlock ηB₀) Fin.elim0 Fin.elim0 (SKV hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqV hm hi hsA t]
    rfl
  unfold Comp
  rw [hvv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.VB
