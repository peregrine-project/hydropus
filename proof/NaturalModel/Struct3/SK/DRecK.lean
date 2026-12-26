import NaturalModel.Struct3.SK.DRec

/-!
# The recursor of `D` realised

Typings under the binders of the minor premise of `step` (`b : B`, `d : D b`, `ih`), the claim
along trees (the unfolded λ□ fixpoint applied to a realizer of a tree realises the value of the
recursor at the tree, at the motive applied to the tree's index and value), and `real_recrD`.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηD : Head ζ (.inductive dSig)}
  (hd : (E.get ηD).block = dBlock ηB) (hb : (E.get ηB).block = bBlock)

/-- The motive type `(b : B) → D b → Sort l`. -/
abbrev motTyD (ηB : Head ζ (.inductive bSig)) (ηD : Head ζ (.inductive dSig)) {n : Nat}
    (l : Level 0) : Expr ζ 0 n :=
  .forallE (mB ηB) (.forallE (.ind ηD 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]) (.sort l))

theorem motTyD_wk {n : Nat} (l : Level 0) :
    (motTyD ηB ηD l : Expr ζ 0 n).wk = motTyD ηB ηD l := by
  simp [motTyD, Expr.wk, Expr.wkFrom, Expr.rename, mB, funext_iff]

include hd hb in
/-- A motive applied to an index. -/
theorem motAppD_typed {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {m b : Expr ζ 0 n} {l : Level 0}
    (hm : E[Δ] ⊢ m : motTyD ηB ηD l) (hbv : E[Δ] ⊢ b : mB ηB) :
    E[Δ] ⊢ .app m b : .forallE (mD ηD b) (.sort l) := by
  have hBt : E[Δ] ⊢ mB ηB : .sort (.succ .zero) := indB_typed hb
  have hVt : E[Δ.snoc (mB ηB)] ⊢ (.forallE (.ind ηD 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)])
      (.sort l) : Expr ζ 0 (n + 1)) : .sort (.imax (.succ .zero) l.succ) := by
    have hv0 : E[Δ.snoc (mB ηB)] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mB ηB := by
      refine EraseProof.Test.NV1.var_of_get (hΔ.snoc ⟨_, hBt⟩) (Fin.last n) ?_
      simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
    have hI := indD_typed hd hv0
    exact .forallEDF hI .sortDF .sortDF
  have hinst : (Expr.forallE (.ind ηD 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)]) (.sort l) :
      Expr ζ 0 (n + 1)).inst b = .forallE (mD ηD b) (.sort l) := by
    simp [Expr.inst, Expr.subst, mD, funext_iff]
  have h := Defeq.appDF hBt hVt hm hbv
    (by rw [hinst]; exact .forallEDF (indD_typed hd hbv) .sortDF .sortDF)
  rw [hinst] at h
  exact h

/-! ## Typings under the binders of the minor of `step` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hm : E[Γ] ⊢ m : motTyD ηB ηD l)
include hd hb hΓ hm

abbrev ΓD1 (ηB : Head ζ (.inductive bSig)) (Γ : Ctx ζ 0 0 n) : Ctx ζ 0 0 (n + 1) :=
  Γ.snoc (mB ηB)
abbrev ΓD2 (ηB : Head ζ (.inductive bSig)) (ηD : Head ζ (.inductive dSig)) (Γ : Ctx ζ 0 0 n) :
    Ctx ζ 0 0 (n + 2) := (ΓD1 ηB Γ).snoc (mD ηD (.var (Fin.last n)))
abbrev ihD (m : Expr ζ 0 n) : Expr ζ 0 (n + 2) :=
  .app (.app m.wk.wk (.var ⟨n, by omega⟩)) (.var (Fin.last (n + 1)))
abbrev ΓD3 (ηB : Head ζ (.inductive bSig)) (ηD : Head ζ (.inductive dSig)) (Γ : Ctx ζ 0 0 n)
    (m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 3) := (ΓD2 ηB ηD Γ).snoc (ihD m)
abbrev codD (ηD : Head ζ (.inductive dSig)) (m : Expr ζ 0 n) : Expr ζ 0 (n + 3) :=
  .app (.app m.wk.wk.wk (.var ⟨n, by omega⟩))
    (mStepD ηD (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩))

omit hm in
theorem hΓD1 : E[ΓD1 ηB Γ] ⊢ ok := hΓ.snoc ⟨_, indB_typed hb⟩

omit hm in
theorem varB1_typed : E[ΓD1 ηB Γ] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓD1 hd hb hΓ) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

omit hm in
theorem hD1 : E[ΓD1 ηB Γ] ⊢ mD ηD (.var (Fin.last n)) : .sort (.succ .zero) :=
  indD_typed hd (varB1_typed hd hb hΓ)

omit hm in
theorem hΓD2 : E[ΓD2 ηB ηD Γ] ⊢ ok := (hΓD1 hd hb hΓ).snoc ⟨_, hD1 hd hb hΓ⟩

omit hm in
theorem varB2_typed : E[ΓD2 ηB ηD Γ] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 2)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓD2 hd hb hΓ) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

omit hm in
theorem varD2_typed : E[ΓD2 ηB ηD Γ] ⊢ (.var (Fin.last (n + 1)) : Expr ζ 0 (n + 2)) :
    mD ηD (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓD2 hd hb hΓ) _ ?_
  simp [Ctx.get, mD, Expr.wk, Expr.wkFrom, funext_iff]
  exact Fin.ext (by simp)

theorem ihD_typed : E[ΓD2 ηB ηD Γ] ⊢ ihD m : .sort l := by
  have hm2 : E[ΓD2 ηB ηD Γ] ⊢ m.wk.wk : motTyD ηB ηD l := by
    have h := (hm.wk (mB ηB)).wk (mD ηD (.var (Fin.last n)))
    rwa [motTyD_wk, motTyD_wk] at h
  have h1 := motAppD_typed hd hb (hΓD2 hd hb hΓ) hm2 (varB2_typed hd hb hΓ)
  have h := Defeq.appDF (indD_typed hd (varB2_typed hd hb hΓ)) .sortDF h1 (varD2_typed hd hb hΓ)
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem hΓD3 : E[ΓD3 ηB ηD Γ m] ⊢ ok := (hΓD2 hd hb hΓ).snoc ⟨_, ihD_typed hd hb hΓ hm⟩

theorem varB3_typed : E[ΓD3 ηB ηD Γ m] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 3)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓD3 hd hb hΓ hm) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

theorem varD3_typed : E[ΓD3 ηB ηD Γ m] ⊢ (.var ⟨n + 1, by omega⟩ : Expr ζ 0 (n + 3)) :
    mD ηD (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓD3 hd hb hΓ hm) _ ?_
  simp [Ctx.get, mD, Expr.wk, Expr.wkFrom, funext_iff]
  exact Fin.ext (by simp)

theorem codD_typed : E[ΓD3 ηB ηD Γ m] ⊢ codD ηD m : .sort l := by
  have hm3 : E[ΓD3 ηB ηD Γ m] ⊢ m.wk.wk.wk : motTyD ηB ηD l := by
    have h := ((hm.wk (mB ηB)).wk (mD ηD (.var (Fin.last n)))).wk (ihD m)
    rwa [motTyD_wk, motTyD_wk, motTyD_wk] at h
  have h1 := motAppD_typed hd hb (hΓD3 hd hb hΓ hm) hm3 (varB3_typed hd hb hΓ hm)
  have hs := stepD_typed hd hb (varB3_typed hd hb hΓ hm) (varD3_typed hd hb hΓ hm)
  have h := Defeq.appDF (indD_typed hd (varB3_typed hd hb hΓ hm)) .sortDF h1 hs
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem piD3_typed : E[ΓD2 ηB ηD Γ] ⊢ .forallE (ihD m) (codD ηD m) : .sort (.imax l l) :=
  .forallEDF (ihD_typed hd hb hΓ hm) (codD_typed hd hb hΓ hm) (codD_typed hd hb hΓ hm)

theorem piD2_typed : E[ΓD1 ηB Γ] ⊢ .forallE (mD ηD (.var (Fin.last n)))
    (.forallE (ihD m) (codD ηD m)) : .sort (.imax (.succ .zero) (.imax l l)) :=
  .forallEDF (hD1 hd hb hΓ) (piD3_typed hd hb hΓ hm) (piD3_typed hd hb hΓ hm)

theorem piD1_typed : E[Γ] ⊢ stepTyD ηB ηD m :
    .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax l l))) :=
  .forallEDF (indB_typed hb) (piD2_typed hd hb hΓ hm) (piD2_typed hd hb hΓ hm)

end Typings

section TreeD

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

theorem treeVal_eqD {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρD)} {ηB₀ : Head ζ₀ (.inductive bSig)}
    {W : TreeRelK (MR hm hi ρD) LBTerm}
    (hsA : ∀ us pv x, (SKD hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρD).Obj} {x : IdxSet (MR hm hi ρD) dSig}
    (t : Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x) :
    Block.treeVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) x t =
      (MR hm hi ρD).enc ⟨1, (SKD hm hi W).codeK (hsA us pv x)⟩
        (((SKD hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_d]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end TreeD

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρD)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρD) LBTerm}
  (hsA : ∀ us pv x, (SKD hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρD) H₀ us)
  (hWD' : ∀ us pv xi t v, W E₀ H₀ (dBlock ηB₀) us pv xi t v ↔ RDt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρD)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρD) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηD s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηD 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρD) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj},
    den E (MR hm hi ρD) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρD) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : motTyD ηB ηD l)
  {γ : Fin n → (MR hm hi ρD).Obj} (hγ : CtxVal E (MR hm hi ρD) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (dSig.nctors s) → (MR hm hi ρD).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρD zv ∧ (SR hm hi ρD).RelO ((MR hm hi ρD).decode
    (den E (MR hm hi ρD) H ν0 Γ (.app (.app m (mF ηB)) (mBaseD ηD)) γ)) (minsv 0 0) zv)
  (hS : Val ρD sv ∧ (SR hm hi ρD).RelO ((MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ
    (stepTyD ηB ηD m) γ)) (minsv 0 1) sv)
include hsA hE₀ hb₀ HS₀ hWD' hE HS hd hb hHc hHi htgt0 hdB hΓ hl0 hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `D` along trees**: the unfolded λ□ fixpoint applied to a realizer of a tree
realises the value of the recursor at the tree, at the motive applied to the index and the tree. -/
theorem rec_claimD :
    ∀ {x : IdxSet (MR hm hi ρD) dSig}
      (t : Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 x) (v : LBTerm),
      RDt hm hi t v →
        CompR ρD ((SR hm hi ρD).RelO ((MR hm hi ρD).decode ((MR hm hi ρD).app
          ((MR hm hi ρD).app (den E (MR hm hi ρD) H ν0 Γ m γ) (x.2 0))
          (Block.treeVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W)
            (l.eval ν0) minsv x t))
          (.app (fnD zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (dBlock (ζ := ζ₀) ηB₀) := dBlock_wf hb₀
  have hS0 : ∀ k, (dBlock (ζ := ζ₀) ηB₀).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKD hm hi W).Small k (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_d] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKD hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    have hidx := hfv.2
    intro v hvr
    rcases c with _ | _ | c
    · -- `base`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hi0 : iv 0 = den E (MR hm hi ρD) H ν0 Γ (mF ηB) γ :=
        (congrFun hidx 0).symm.trans (congrFun (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 Fin.elim0) 0)
      have hL := htv.trans (show _ = den E (MR hm hi ρD) H ν0 Γ (mBaseD ηD) γ by
        rw [mBaseD, den_ctor, hHc]
        congr 1 <;> funext i <;> exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, den_app, ← hL, ← hi0] at hZ2
      obtain rfl : v = .construct iidD 0 List.nil := hvr.2.1 rfl
      have hev := ev_fnD_base hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `step`
      obtain ⟨vb, vd, rfl, hvb, hrb, hrd⟩ := hvr.2.2 (by simp)
      set a0 := fv ⟨0, Nat.zero_lt_one⟩ with ha0
      have hi1 : iv 0 = a0 :=
        (congrFun hidx 0).symm.trans (congrFun (tgt_stepD hm hi Fin.elim0 Fin.elim0 fv) 0)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi ρD) H₀ Fin.elim0 (Block.fieldCtx (dBlock ηB₀) 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (dSig.nparams + (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (dSig.nparams + (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (m := dSig.nparams + (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields) (n := 0)
            (Fin.append (m := dSig.nparams) (n := (dSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
              (Fin.elim0 : Fin dSig.nparams → (MR hm hi ρD).Obj) fv)
            (Fin.elim0 : Fin 0 → (MR hm hi ρD).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by simp at hf; omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKD hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
          (SKD hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
            (SKD hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
          (SKD hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
            (SKD hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hvd := rdt_val hm hi _ (hrd ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hsrc2 : (Block.src E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 = fun _ => a0 :=
        src_stepD hm hi Fin.elim0 Fin.elim0 iv hc fv hfv _
      have hA0 : (SR hm hi ρD).RelO ((MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ (mB ηB) γ))
          a0 vb := by
        rw [hdB]; exact hrb ⟨0, Nat.zero_lt_one⟩
      have hγ1 : CtxVal E (MR hm hi ρD) H ν0 (ΓD1 ηB Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρD).relO_mem hA0⟩
      have hrT : (SR hm hi ρD).RelO ((MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 (ΓD1 ηB Γ)
          (mD ηD (.var (Fin.last n))) (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0))) T vd := by
        have hiv : (fun _ => den E (MR hm hi ρD) H ν0 (ΓD1 ηB Γ) (.var (Fin.last n))
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0)) =
            (Block.src E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩
              ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 := by
          rw [hsrc2]
          funext i
          rw [den_var]
          exact Fin.snoc_last (α := fun _ => (MR hm hi ρD).Obj) _ _
        rw [decode_D hm hi hsA hHi _ _ hiv, hT, treeVal_eqD hm hi hsA]
        exact (SR hm hi ρD).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWD' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrd _)))
      have hγ2 : CtxVal E (MR hm hi ρD) H ν0 (ΓD2 ηB ηD Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) T) :=
        ctxVal_init.2 ⟨hγ1, (SR hm hi ρD).relO_mem hrT⟩
      have hm1 := hmt.wk (mB ηB)
      have hm2 := hm1.wk (mD ηD (.var (Fin.last n)))
      have hdI : den E (MR hm hi ρD) H ν0 (ΓD2 ηB ηD Γ) (ihD m)
          (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) T) =
          (MR hm hi ρD).app ((MR hm hi ρD).app (den E (MR hm hi ρD) H ν0 Γ m γ) a0) T := by
        simp only [ihD, den_app]
        rw [den_wk hE (hΓD1 hd hb hΓ) (s := mD ηD (.var (Fin.last n))) ⟨_, hD1 hd hb hΓ⟩ hm1,
          den_wk hE hΓ (s := mB ηB) ⟨_, indB_typed hb⟩ hmt, den_var, den_var]
        congr 1
        · congr 1
          simp [Fin.snoc, a0]
        · exact Fin.snoc_last (α := fun _ => (MR hm hi ρD).Obj) _ _
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ vd (hrd _)
      rw [show (Block.src E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 0 = a0 from congrFun hsrc2 0] at CI
      have CI' := compR_fwd (fun r hr => ev_fixD_app hzc hsc (.atom rfl) hvd.1.1 hr) CI
      have hl1 : (Level.imax (.succ .zero) (Level.imax l l)).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0)
      have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρD) hE HS hΓ (indB_typed hb)
        (piD2_typed hd hb hΓ hmt) hl1 hγ hS.2 hvb hA0
      have D2 : CompR ρD ((SR hm hi ρD).RelO ((MR hm hi ρD).decode
          (den E (MR hm hi ρD) H ν0 (ΓD2 ηB ηD Γ) (.forallE (ihD m) (codD ηD m))
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) T)))
          ((MR hm hi ρD).app ((MR hm hi ρD).app (minsv 0 ⟨0 + 1, hc⟩) a0) T))
          (.app (.app sv vb) vd) := by
        refine compR_app ρD C1.1 ⟨vd, hvd.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hvd.1.1
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        exact comp_app_val (S := SR hm hi ρD) hE HS (hΓD1 hd hb hΓ) (hD1 hd hb hΓ)
          (piD3_typed hd hb hΓ hmt) hl2 hγ1 hrf hvd hrT
      have D3 : CompR ρD ((SR hm hi ρD).RelO ((MR hm hi ρD).decode
          (den E (MR hm hi ρD) H ν0 (ΓD3 ηB ηD Γ m) (codD ηD m)
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) T) IH)))
          ((MR hm hi ρD).app ((MR hm hi ρD).app ((MR hm hi ρD).app (minsv 0 ⟨0 + 1, hc⟩) a0) T) IH))
          (.app (.app (.app sv vb) vd) (.app (fixD zv sv) vd)) := by
        refine compR_app ρD D2.1 CI'.1 (fun wf wI hwf hwI => ?_)
        obtain ⟨-, hrf⟩ := D2.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        refine comp_app_val (S := SR hm hi ρD) hE HS (hΓD2 hd hb hΓ) (ihD_typed hd hb hΓ hmt)
          (codD_typed hd hb hΓ hmt) hl0 hγ2 hrf hvI ?_
        rw [hdI, hT, hIH]
        exact hrI
      have hdC : den E (MR hm hi ρD) H ν0 (ΓD3 ηB ηD Γ m) (codD ηD m)
          (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρD).Obj) γ a0) T) IH) =
          (MR hm hi ρD).app ((MR hm hi ρD).app (den E (MR hm hi ρD) H ν0 Γ m γ) a0)
            (Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) 0
              ⟨0 + 1, hc⟩ fv
              (Block.recFieldVals E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0
                (SKD hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch)) := by
        simp only [codD, den_app, mStepD, den_ctor]
        rw [den_wk hE (hΓD2 hd hb hΓ) (s := ihD m) ⟨_, ihD_typed hd hb hΓ hmt⟩ hm2,
          den_wk hE (hΓD1 hd hb hΓ) (s := mD ηD (.var (Fin.last n))) ⟨_, hD1 hd hb hΓ⟩ hm1,
          den_wk hE hΓ (s := mB ηB) ⟨_, indB_typed hb⟩ hmt, hHc]
        congr 1
        · congr 1
          simp [den_var, Fin.snoc, a0]
        · congr 1
          · funext j; exact j.elim0
          · funext j; exact j.elim0
          · funext j
            fin_cases j
            simp [den_var, Fin.snoc, a0]
          · funext j
            fin_cases j
            simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun r hr => ev_fnD_step hzc hsc hvb.1 hvb.2 hvd.1 hvd.2 hr) ?_
      refine compR_mono ρD (fun w hw => ?_) D3
      rw [hdC] at hw
      rw [htv, show (⟨0, iv⟩ : IdxSet (MR hm hi ρD) dSig).2 0 = _ from hi1]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end Claim

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρD)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρD) LBTerm}
  (hsA : ∀ us pv x, (SKD hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρD) H₀ us)
  (hWD' : ∀ us pv xi t v, W E₀ H₀ (dBlock ηB₀) us pv xi t v ↔ RDt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρD)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρD) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηD s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηD 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv (SKD hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρD) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρD).Obj},
    den E (MR hm hi ρD) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρD) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηD 0 us u pv mv mins iv maj =
    recrVal (SKD hm hi W) ζ₀ E₀ H₀ dSig (dBlock ηB₀) 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηD s ms m = mkApps recHD (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ hb₀ HS₀ hWD' hE HS hd hb hHc hHi htgt0 hdB hHr hEpr in
/-- **The recursor of `D` is realised by the canonical λ□ fixpoint**, at every index. The node may
have arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrD {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin dSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin dSig.nparams → Expr ζ 0 n} {ms : Fin dSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin dSig.nsorts) → Fin (dSig.nctors s) → Expr ζ 0 n}
    {is : Fin (dSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηD).block.motiveType ηD ls ps l s)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηD s ls l ps' ms' mins' is' maj' ≡ .recr ηD s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηD).block.caseFnType ηD ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηD s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρD) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηD).block.caseFnType ηD ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρD) Ep (canonPf E) Γ maj' (.ind ηD s ls ps is)) :
    Real E H (SR hm hi ρD) Ep (canonPf E) Γ (.recr ηD s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl0
  have hp : canonPf E Γ (.recr ηD s ls l ps' ms' mins' is' maj') = false := by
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
  change Comp (SR hm hi ρD) _ _ (substl σ (.app (.app (.app recHD (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ
      (.ind ηD 0 Fin.elim0 Fin.elim0 ![b]) γ) =
      ⟨1, (SKD hm hi W).codeK (hsA Fin.elim0 Fin.elim0
        ⟨0, fun _ => den E (MR hm hi ρD) H ν0 Γ b γ⟩)⟩ :=
    decode_D hm hi hsA hHi b γ rfl
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKD hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
    ⟨0, fun _ => den E (MR hm hi ρD) H ν0 Γ b γ⟩)) y with ht
  have hyt : (MR hm hi ρD).enc _ y =
      (MR hm hi ρD).enc ⟨1, (SKD hm hi W).codeK (hsA Fin.elim0 Fin.elim0
        ⟨0, fun _ => den E (MR hm hi ρD) H ν0 Γ b γ⟩)⟩
        (((SKD hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0
          ⟨0, fun _ => den E (MR hm hi ρD) H ν0 Γ b γ⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RDt hm hi t w := (hWD' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : motTyD ηB ηD l := by
    have h := hms 0; rw [motiveType_D hd] at h; exact h
  have hZ : Val ρD zv ∧ (SR hm hi ρD).RelO ((MR hm hi ρD).decode
      (den E (MR hm hi ρD) H ν0 Γ (.app (.app (ms 0) (mF ηB)) (mBaseD ηD)) γ))
      (den E (MR hm hi ρD) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_baseD hd, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρD sv ∧ (SR hm hi ρD).RelO ((MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ
      (stepTyD ηB ηD (ms 0)) γ)) (den E (MR hm hi ρD) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_stepD hd, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimD hd hb hm hi hsA hE₀ hb₀ HS₀ hWD' hE HS hHc hHi htgt0 hdB hΓ hl0 hmt hγ
    (minsv := fun s c => den E (MR hm hi ρD) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixD_app hZv.2 hSv.2 (ev_headD hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hvv : den E (MR hm hi ρD) H ν0 Γ (.recr ηD 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρD) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqD hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρD) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    have e3 : (fun i => den E (MR hm hi ρD) H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) =
      fun _ => den E (MR hm hi ρD) H ν0 Γ b γ := funext fun i => by fin_cases i; rfl
    simp only [e1, e2, e3]
    exact Block.recrVal_treeVal (level_d Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρD).decode (den E (MR hm hi ρD) H ν0 Γ
      (Inductive.motiveResult (ms 0) ![b] maj) γ) =
      (MR hm hi ρD).decode ((MR hm hi ρD).app ((MR hm hi ρD).app
        (den E (MR hm hi ρD) H ν0 Γ (ms 0) γ) (den E (MR hm hi ρD) H ν0 Γ b γ))
        (Block.treeVal E₀ (MR hm hi ρD) H₀ (dBlock ηB₀) Fin.elim0 Fin.elim0 (SKD hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqD hm hi hsA t]
    rfl
  unfold Comp
  rw [hvv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.DB
