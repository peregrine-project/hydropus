import NaturalModel.Struct3.SK.PRec

/-!
# The recursor of `VecB` realised

Typings under the binders of the minor premise of `cons` (`b : B`, `a : A`, `v : VecB A b`, `ih`),
the claim along trees (the unfolded λ□ fixpoint applied to a realizer of a tree realises the value
of the recursor at the tree, at the motive applied to the tree's index and value), and
`real_recrP`.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηP : Head ζ (.inductive pSig)}
  (hp : (E.get ηP).block = pBlock ηB) (hb : (E.get ηB).block = bBlock)

/-- The motive type `(b : B) → VecB A b → Sort l`. -/
abbrev motTyP (ηB : Head ζ (.inductive bSig)) (ηP : Head ζ (.inductive pSig)) {n : Nat}
    (A : Expr ζ 0 n) (l : Level 0) : Expr ζ 0 n :=
  .forallE (mB ηB) (.forallE (mP ηP A.wk (.var (Fin.last n))) (.sort l))

theorem mP_wk {n : Nat} (A b : Expr ζ 0 n) : (mP ηP A b).wk = mP ηP A.wk b.wk := by
  simp [mP, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_one]

theorem motTyP_wk {n : Nat} (A : Expr ζ 0 n) (l : Level 0) :
    (motTyP ηB ηP A l).wk = motTyP ηB ηP A.wk l := by
  unfold motTyP
  rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_forallE (Nat.le_succ n)]
  simp only [mP, mB, Expr.wkFrom_ind]
  congr 3
  all_goals first
    | (funext i; exact i.elim0)
    | (funext i; fin_cases i; exact Expr.wk_wkFrom (Nat.le_refl n) A)
    | (funext i; fin_cases i; simp [Ren.wkFrom, Fin.ext_iff])

include hp hb in
/-- A motive applied to an index. -/
theorem motAppP_typed {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {A m b : Expr ζ 0 n}
    {l : Level 0} (hA : E[Δ] ⊢ A : .sort (.succ .zero)) (hm : E[Δ] ⊢ m : motTyP ηB ηP A l)
    (hbv : E[Δ] ⊢ b : mB ηB) :
    E[Δ] ⊢ .app m b : .forallE (mP ηP A b) (.sort l) := by
  have hBt : E[Δ] ⊢ mB ηB : .sort (.succ .zero) := indB_typed hb
  have hVt : E[Δ.snoc (mB ηB)] ⊢ (.forallE (mP ηP A.wk (.var (Fin.last n))) (.sort l) :
      Expr ζ 0 (n + 1)) : .sort (.imax (.succ .zero) l.succ) := by
    have hv0 : E[Δ.snoc (mB ηB)] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mB ηB := by
      refine EraseProof.Test.NV1.var_of_get (hΔ.snoc ⟨_, hBt⟩) (Fin.last n) ?_
      simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
    have hI := indP_typed hp (hA.wk (mB ηB)) hv0
    exact .forallEDF hI .sortDF .sortDF
  have hinst : (Expr.forallE (mP ηP A.wk (.var (Fin.last n))) (.sort l) :
      Expr ζ 0 (n + 1)).inst b = .forallE (mP ηP A b) (.sort l) := by
    simp [Expr.inst, Expr.subst, mP, funext_iff, Fin.forall_fin_one]
    exact Expr.inst_wk A b
  have h := Defeq.appDF hBt hVt hm hbv
    (by rw [hinst]; exact .forallEDF (indP_typed hp hA hbv) .sortDF .sortDF)
  rw [hinst] at h
  exact h

/-! ## Typings under the binders of the minor of `cons` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A m : Expr ζ 0 n} {l : Level 0}
  (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hm : E[Γ] ⊢ m : motTyP ηB ηP A l)
include hp hb hΓ hA hm

abbrev ΓP1 (ηB : Head ζ (.inductive bSig)) (Γ : Ctx ζ 0 0 n) : Ctx ζ 0 0 (n + 1) :=
  Γ.snoc (mB ηB)
abbrev ΓP2 (ηB : Head ζ (.inductive bSig)) (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n) :
    Ctx ζ 0 0 (n + 2) := (ΓP1 ηB Γ).snoc A.wk
abbrev ΓP3 (ηB : Head ζ (.inductive bSig)) (ηP : Head ζ (.inductive pSig)) (Γ : Ctx ζ 0 0 n)
    (A : Expr ζ 0 n) : Ctx ζ 0 0 (n + 3) :=
  (ΓP2 ηB Γ A).snoc (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
abbrev ihP (m : Expr ζ 0 n) : Expr ζ 0 (n + 3) :=
  .app (.app m.wk.wk.wk (.var ⟨n, by omega⟩)) (.var ⟨n + 2, by omega⟩)
abbrev ΓP4 (ηB : Head ζ (.inductive bSig)) (ηP : Head ζ (.inductive pSig)) (Γ : Ctx ζ 0 0 n)
    (A m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 4) := (ΓP3 ηB ηP Γ A).snoc (ihP m)
abbrev codP (ηP : Head ζ (.inductive pSig)) (A m : Expr ζ 0 n) : Expr ζ 0 (n + 4) :=
  .app (.app m.wk.wk.wk.wk (.var ⟨n, by omega⟩))
    (mCons ηP A.wk.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩) (.var ⟨n + 2, by omega⟩))

omit hp hm in
theorem hΓP1 : E[ΓP1 ηB Γ] ⊢ ok := hΓ.snoc ⟨_, indB_typed hb⟩

omit hp hm in
theorem hA1P : E[ΓP1 ηB Γ] ⊢ A.wk : .sort (.succ .zero) := hA.wk (mB ηB)

omit hp hm in
theorem hΓP2 : E[ΓP2 ηB Γ A] ⊢ ok := (hΓP1 hb hΓ hA).snoc ⟨_, hA1P hb hΓ hA⟩

omit hp hm in
theorem hA2P : E[ΓP2 ηB Γ A] ⊢ A.wk.wk : .sort (.succ .zero) := (hA1P hb hΓ hA).wk A.wk

omit hp hm in
theorem varB2P_typed : E[ΓP2 ηB Γ A] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 2)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓP2 hb hΓ hA) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

omit hm in
theorem hP2 : E[ΓP2 ηB Γ A] ⊢ mP ηP A.wk.wk (.var ⟨n, by omega⟩) : .sort (.succ .zero) :=
  indP_typed hp (hA2P hb hΓ hA) (varB2P_typed hb hΓ hA)

omit hm in
theorem hΓP3 : E[ΓP3 ηB ηP Γ A] ⊢ ok := (hΓP2 hb hΓ hA).snoc ⟨_, hP2 hp hb hΓ hA⟩

omit hm in
theorem hA3P : E[ΓP3 ηB ηP Γ A] ⊢ A.wk.wk.wk : .sort (.succ .zero) :=
  (hA2P hb hΓ hA).wk _

omit hm in
theorem varB3P_typed : E[ΓP3 ηB ηP Γ A] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 3)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓP3 hp hb hΓ hA) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

omit hm in
theorem varV3P_typed : E[ΓP3 ηB ηP Γ A] ⊢ (.var ⟨n + 2, by omega⟩ : Expr ζ 0 (n + 3)) :
    mP ηP A.wk.wk.wk (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓP3 hp hb hΓ hA) _ ?_
  simp only [Ctx.get]
  rw [mP_wk]
  simp [Expr.wk, Expr.wkFrom, Fin.ext_iff]

theorem ihP_typed : E[ΓP3 ηB ηP Γ A] ⊢ ihP m : .sort l := by
  have hm3 : E[ΓP3 ηB ηP Γ A] ⊢ m.wk.wk.wk : motTyP ηB ηP A.wk.wk.wk l := by
    have h := ((hm.wk (mB ηB)).wk A.wk).wk (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
    rwa [motTyP_wk, motTyP_wk, motTyP_wk] at h
  have h1 := motAppP_typed hp hb (hΓP3 hp hb hΓ hA) (hA3P hp hb hΓ hA) hm3
    (varB3P_typed hp hb hΓ hA)
  have h := Defeq.appDF (indP_typed hp (hA3P hp hb hΓ hA) (varB3P_typed hp hb hΓ hA)) .sortDF h1
    (varV3P_typed hp hb hΓ hA) (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem hΓP4 : E[ΓP4 ηB ηP Γ A m] ⊢ ok := (hΓP3 hp hb hΓ hA).snoc ⟨_, ihP_typed hp hb hΓ hA hm⟩

theorem hA4P : E[ΓP4 ηB ηP Γ A m] ⊢ A.wk.wk.wk.wk : .sort (.succ .zero) :=
  (hA3P hp hb hΓ hA).wk _

theorem varB4P_typed : E[ΓP4 ηB ηP Γ A m] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 4)) : mB ηB := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hb hΓ hA hm) _ ?_
  simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]

theorem varA4P_typed : E[ΓP4 ηB ηP Γ A m] ⊢ (.var ⟨n + 1, by omega⟩ : Expr ζ 0 (n + 4)) :
    A.wk.wk.wk.wk := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hb hΓ hA hm) _ ?_
  simp [Ctx.get]

theorem varV4P_typed : E[ΓP4 ηB ηP Γ A m] ⊢ (.var ⟨n + 2, by omega⟩ : Expr ζ 0 (n + 4)) :
    mP ηP A.wk.wk.wk.wk (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hb hΓ hA hm) _ ?_
  simp [Ctx.get, mP_wk]

theorem codP_typed : E[ΓP4 ηB ηP Γ A m] ⊢ codP ηP A m : .sort l := by
  have hm4 : E[ΓP4 ηB ηP Γ A m] ⊢ m.wk.wk.wk.wk : motTyP ηB ηP A.wk.wk.wk.wk l := by
    have h := (((hm.wk (mB ηB)).wk A.wk).wk (mP ηP A.wk.wk (.var ⟨n, by omega⟩))).wk (ihP m)
    rwa [motTyP_wk, motTyP_wk, motTyP_wk, motTyP_wk] at h
  have hb4 := varB4P_typed hp hb hΓ hA hm
  have h1 := motAppP_typed hp hb (hΓP4 hp hb hΓ hA hm) (hA4P hp hb hΓ hA hm) hm4 hb4
  have hc := cons_typed hp hb (hA4P hp hb hΓ hA hm) hb4 (varA4P_typed hp hb hΓ hA hm)
    (varV4P_typed hp hb hΓ hA hm)
  have h := Defeq.appDF (indP_typed hp (hA4P hp hb hΓ hA hm) hb4) .sortDF h1 hc
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem piP4_typed : E[ΓP3 ηB ηP Γ A] ⊢ .forallE (ihP m) (codP ηP A m) : .sort (.imax l l) :=
  .forallEDF (ihP_typed hp hb hΓ hA hm) (codP_typed hp hb hΓ hA hm) (codP_typed hp hb hΓ hA hm)

theorem piP3_typed : E[ΓP2 ηB Γ A] ⊢ .forallE (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (ihP m) (codP ηP A m)) : .sort (.imax (.succ .zero) (.imax l l)) :=
  .forallEDF (hP2 hp hb hΓ hA) (piP4_typed hp hb hΓ hA hm) (piP4_typed hp hb hΓ hA hm)

theorem piP2_typed : E[ΓP1 ηB Γ] ⊢ .forallE A.wk (.forallE (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (ihP m) (codP ηP A m))) :
    .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax l l))) :=
  .forallEDF (hA1P hb hΓ hA) (piP3_typed hp hb hΓ hA hm) (piP3_typed hp hb hΓ hA hm)

theorem piP1_typed : E[Γ] ⊢ consTyP ηB ηP A m :
    .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax l l)))) :=
  .forallEDF (indB_typed hb) (piP2_typed hp hb hΓ hA hm) (piP2_typed hp hb hΓ hA hm)

end Typings

section TreeP

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

theorem treeVal_eqP {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρP)} {ηB₀ : Head ζ₀ (.inductive bSig)}
    {W : TreeRelK (MR hm hi ρP) LBTerm}
    (hsA : ∀ us pv x, (SKP hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρP).Obj} {x : IdxSet (MR hm hi ρP) pSig}
    (t : Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x) :
    Block.treeVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) x t =
      (MR hm hi ρP).enc ⟨1, (SKP hm hi W).codeK (hsA us pv x)⟩
        (((SKP hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_p]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end TreeP

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρP)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρP) LBTerm}
  (hsA : ∀ us pv x, (SKP hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρP) H₀ us)
  (hWP' : ∀ us pv xi t v, W E₀ H₀ (pBlock ηB₀) us pv xi t v ↔ RPt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρP)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρP) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηP s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηP 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρP) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj},
    den E (MR hm hi ρP) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρP) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hmt : E[Γ] ⊢ m : motTyP ηB ηP A l)
  {γ : Fin n → (MR hm hi ρP).Obj} (hγ : CtxVal E (MR hm hi ρP) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (pSig.nctors s) → (MR hm hi ρP).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρP zv ∧ (SR hm hi ρP).RelO ((MR hm hi ρP).decode
    (den E (MR hm hi ρP) H ν0 Γ (.app (.app m (mF ηB)) (mNil ηP A)) γ)) (minsv 0 0) zv)
  (hS : Val ρP sv ∧ (SR hm hi ρP).RelO ((MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ
    (consTyP ηB ηP A m) γ)) (minsv 0 1) sv)
include hsA hE₀ hb₀ HS₀ hWP' hE HS hp hb hHc hHi htgt0 hdB hΓ hl0 hA hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `VecB` along trees**: the unfolded λ□ fixpoint applied to a realizer of a
tree realises the value of the recursor at the tree, at the motive applied to the index and the
tree. -/
theorem rec_claimP :
    ∀ {x : IdxSet (MR hm hi ρP) pSig}
      (t : Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) x) (v : LBTerm),
      RPt hm hi t v →
        CompR ρP ((SR hm hi ρP).RelO ((MR hm hi ρP).decode ((MR hm hi ρP).app
          ((MR hm hi ρP).app (den E (MR hm hi ρP) H ν0 Γ m γ) (x.2 0))
          (Block.treeVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) (l.eval ν0) minsv x t))
          (.app (fnP zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (pBlock (ζ := ζ₀) ηB₀) := pBlock_wf hb₀
  have hS0 : ∀ k, (pBlock (ζ := ζ₀) ηB₀).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKP hm hi W).Small k (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_p] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKP hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    have hidx := hfv.2
    intro v hvr
    rcases c with _ | _ | c
    · -- `nil`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hi0 : iv 0 = den E (MR hm hi ρP) H ν0 Γ (mF ηB) γ :=
        (congrFun hidx 0).symm.trans (congrFun (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 _) 0)
      have hL := htv.trans (show _ = den E (MR hm hi ρP) H ν0 Γ (mNil ηP A) γ by
        rw [mNil, den_ctor, hHc]
        congr 1
        · funext i; exact i.elim0
        · funext i; fin_cases i; rfl
        · funext i; exact i.elim0
        · funext i; exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, den_app, ← hL, ← hi0] at hZ2
      obtain rfl : v = .construct iidP 0 List.nil := hvr.2.1 rfl
      have hev := ev_fnP_nil hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `cons`
      obtain ⟨vb, va, vv, rfl, hvb, hva, hrb, hra, hrv⟩ := hvr.2.2 (by simp)
      set b0 := fv ⟨0, by simp⟩ with hb0
      set a0 := fv ⟨1, by simp⟩ with ha0
      have hi1 : iv 0 = b0 :=
        (congrFun hidx 0).symm.trans (congrFun (tgt_consP hm hi Fin.elim0 _ fv) 0)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi ρP) H₀ Fin.elim0 (Block.fieldCtx (pBlock ηB₀) 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (pSig.nparams + (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (pSig.nparams + (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (m := pSig.nparams + (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields) (n := 0)
            (Fin.append (m := pSig.nparams) (n := (pSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
              (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) fv)
            (Fin.elim0 : Fin 0 → (MR hm hi ρP).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by simp at hf; omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKP hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
          (SKP hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
            (SKP hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
          (SKP hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
            (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
            (SKP hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hvv := rpt_val hm hi _ (hrv ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hsrc2 : (Block.src E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 = fun _ => b0 :=
        src_consP hm hi Fin.elim0 _ iv hc fv hfv _
      have hB0 : (SR hm hi ρP).RelO ((MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ (mB ηB) γ))
          b0 vb := by
        rw [hdB]; exact hrb
      have hγ1 : CtxVal E (MR hm hi ρP) H ν0 (ΓP1 ηB Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρP).relO_mem hB0⟩
      have hdA1 : den E (MR hm hi ρP) H ν0 (ΓP1 ηB Γ) A.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) = den E (MR hm hi ρP) H ν0 Γ A γ :=
        den_wk hE hΓ (s := mB ηB) ⟨_, indB_typed hb⟩ hA γ b0
      have hA0 : (SR hm hi ρP).RelO ((MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 (ΓP1 ηB Γ) A.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0))) a0 va := by
        rw [hdA1]; exact hra
      have hγ2 : CtxVal E (MR hm hi ρP) H ν0 (ΓP2 ηB Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) :=
        ctxVal_init.2 ⟨hγ1, (SR hm hi ρP).relO_mem hA0⟩
      have hdA2 : den E (MR hm hi ρP) H ν0 (ΓP2 ηB Γ A) A.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) =
          den E (MR hm hi ρP) H ν0 Γ A γ := by
        rw [den_wk hE (hΓP1 hb hΓ hA) (s := A.wk) ⟨_, hA1P hb hΓ hA⟩ (hA1P hb hΓ hA), hdA1]
      have hrT : (SR hm hi ρP).RelO ((MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 (ΓP2 ηB Γ A)
          (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0))) T vv := by
        have hiv : (fun _ => den E (MR hm hi ρP) H ν0 (ΓP2 ηB Γ A) (.var ⟨n, by omega⟩)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0)) =
            (Block.src E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
              (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) ⟨0, iv⟩
              ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 := by
          rw [hsrc2]
          funext i
          simp [den_var, Fin.snoc, b0]
        rw [decode_P hm hi hsA hHi _ _ _ hiv]
        simp only [hdA2]
        rw [hT, treeVal_eqP hm hi hsA]
        exact (SR hm hi ρP).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWP' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrv _)))
      have hγ3 : CtxVal E (MR hm hi ρP) H ν0 (ΓP3 ηB ηP Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) :=
        ctxVal_init.2 ⟨hγ2, (SR hm hi ρP).relO_mem hrT⟩
      have hm1 := hmt.wk (mB ηB)
      have hm2 := hm1.wk A.wk
      have hm3 := hm2.wk (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
      have hdm3 : den E (MR hm hi ρP) H ν0 (ΓP3 ηB ηP Γ A) m.wk.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) =
          den E (MR hm hi ρP) H ν0 Γ m γ := by
        rw [den_wk hE (hΓP2 hb hΓ hA) (s := mP ηP A.wk.wk (.var ⟨n, by omega⟩))
            ⟨_, hP2 hp hb hΓ hA⟩ hm2,
          den_wk hE (hΓP1 hb hΓ hA) (s := A.wk) ⟨_, hA1P hb hΓ hA⟩ hm1,
          den_wk hE hΓ (s := mB ηB) ⟨_, indB_typed hb⟩ hmt]
      have hdI : den E (MR hm hi ρP) H ν0 (ΓP3 ηB ηP Γ A) (ihP m)
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) =
          (MR hm hi ρP).app ((MR hm hi ρP).app (den E (MR hm hi ρP) H ν0 Γ m γ) b0) T := by
        simp only [ihP, den_app]
        rw [hdm3, den_var, den_var]
        congr 1
        · congr 1
          simp [Fin.snoc, b0]
        · simp [Fin.snoc, T]
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ vv (hrv _)
      rw [show (Block.src E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
          (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 0 = b0 from congrFun hsrc2 0] at CI
      have CI' := compR_fwd (fun r hr => ev_fixP_app hzc hsc (.atom rfl) hvv.1.1 hr) CI
      have hl1 : (Level.imax (.succ .zero) (Level.imax (.succ .zero) (Level.imax l l))).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0))
      have hl2 : (Level.imax (.succ .zero) (Level.imax l l)).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0)
      have hl3 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρP) hE HS hΓ (indB_typed hb)
        (piP2_typed hp hb hΓ hA hmt) hl1 hγ hS.2 hvb hB0
      have D2 : CompR ρP ((SR hm hi ρP).RelO ((MR hm hi ρP).decode
          (den E (MR hm hi ρP) H ν0 (ΓP2 ηB Γ A) (.forallE (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
            (.forallE (ihP m) (codP ηP A m)))
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0)))
          ((MR hm hi ρP).app ((MR hm hi ρP).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0))
          (.app (.app sv vb) va) := by
        refine compR_app ρP C1.1 ⟨va, hva.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hva.1.1
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        exact comp_app_val (S := SR hm hi ρP) hE HS (hΓP1 hb hΓ hA) (hA1P hb hΓ hA)
          (piP3_typed hp hb hΓ hA hmt) hl2 hγ1 hrf hva hA0
      have D3 : CompR ρP ((SR hm hi ρP).RelO ((MR hm hi ρP).decode
          (den E (MR hm hi ρP) H ν0 (ΓP3 ηB ηP Γ A) (.forallE (ihP m) (codP ηP A m))
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T)))
          ((MR hm hi ρP).app ((MR hm hi ρP).app ((MR hm hi ρP).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0) T))
          (.app (.app (.app sv vb) va) vv) := by
        refine compR_app ρP D2.1 ⟨vv, hvv.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hvv.1.1
        obtain ⟨-, hrf⟩ := D2.2 wf hwf
        exact comp_app_val (S := SR hm hi ρP) hE HS (hΓP2 hb hΓ hA) (hP2 hp hb hΓ hA)
          (piP4_typed hp hb hΓ hA hmt) hl3 hγ2 hrf hvv hrT
      have D4 : CompR ρP ((SR hm hi ρP).RelO ((MR hm hi ρP).decode
          (den E (MR hm hi ρP) H ν0 (ΓP4 ηB ηP Γ A m) (codP ηP A m)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
                (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) IH)))
          ((MR hm hi ρP).app ((MR hm hi ρP).app ((MR hm hi ρP).app
            ((MR hm hi ρP).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0) T) IH))
          (.app (.app (.app (.app sv vb) va) vv) (.app (fixP zv sv) vv)) := by
        refine compR_app ρP D3.1 CI'.1 (fun wf wI hwf hwI => ?_)
        obtain ⟨-, hrf⟩ := D3.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        refine comp_app_val (S := SR hm hi ρP) hE HS (hΓP3 hp hb hΓ hA) (ihP_typed hp hb hΓ hA hmt)
          (codP_typed hp hb hΓ hA hmt) hl0 hγ3 hrf hvI ?_
        rw [hdI, hT, hIH]
        exact hrI
      have hdA4 : den E (MR hm hi ρP) H ν0 (ΓP4 ηB ηP Γ A m) A.wk.wk.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) IH) =
          den E (MR hm hi ρP) H ν0 Γ A γ := by
        rw [den_wk hE (hΓP3 hp hb hΓ hA) (s := ihP m) ⟨_, ihP_typed hp hb hΓ hA hmt⟩
            (hA3P hp hb hΓ hA),
          den_wk hE (hΓP2 hb hΓ hA) (s := mP ηP A.wk.wk (.var ⟨n, by omega⟩))
            ⟨_, hP2 hp hb hΓ hA⟩ (hA2P hb hΓ hA), hdA2]
      have hdC : den E (MR hm hi ρP) H ν0 (ΓP4 ηB ηP Γ A m) (codP ηP A m)
          (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρP).Obj) γ b0) a0) T) IH) =
          (MR hm hi ρP).app ((MR hm hi ρP).app (den E (MR hm hi ρP) H ν0 Γ m γ) b0)
            (Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
              (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) 0
              ⟨0 + 1, hc⟩ fv
              (Block.recFieldVals E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
                (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
                (SKP hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch)) := by
        simp only [codP, den_app, mCons, den_ctor]
        rw [den_wk hE (hΓP3 hp hb hΓ hA) (s := ihP m) ⟨_, ihP_typed hp hb hΓ hA hmt⟩ hm3, hdm3, hHc]
        congr 1
        · congr 1
          simp [den_var, Fin.snoc, b0]
        · congr 1
          · funext j; exact j.elim0
          · funext j
            fin_cases j
            exact hdA4
          · funext j
            fin_cases j
            · simp [den_var, Fin.snoc, b0]
            · simp [den_var, Fin.snoc, a0]
          · funext j
            fin_cases j
            simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun r hr => ev_fnP_cons hzc hsc hvb.1 hvb.2 hva.1 hva.2 hvv.1 hvv.2 hr) ?_
      refine compR_mono ρP (fun w hw => ?_) D4
      rw [hdC] at hw
      rw [htv, show (⟨0, iv⟩ : IdxSet (MR hm hi ρP) pSig).2 0 = _ from hi1]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end Claim

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρP)} {ηB₀ : Head ζ₀ (.inductive bSig)}
  {W : TreeRelK (MR hm hi ρP) LBTerm}
  (hsA : ∀ us pv x, (SKP hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv x))
  (hE₀ : EnvWF E₀) (hb₀ : (E₀.get ηB₀).block = bBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρP) H₀ us)
  (hWP' : ∀ us pv xi t v, W E₀ H₀ (pBlock ηB₀) us pv xi t v ↔ RPt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρP)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρP) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηP s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηP 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv (SKP hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρP) H ν0 Γ (mF ηB) γ)
  (hdB : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρP).Obj},
    den E (MR hm hi ρP) H ν0 Γ (mB ηB) γ =
      den E₀ (MR hm hi ρP) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mB ηB₀) Fin.elim0)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηP 0 us u pv mv mins iv maj =
    recrVal (SKP hm hi W) ζ₀ E₀ H₀ pSig (pBlock ηB₀) 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηP s ms m = mkApps recHP (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ hb₀ HS₀ hWP' hE HS hp hb hHc hHi htgt0 hdB hHr hEpr in
/-- **The recursor of `VecB` is realised by the canonical λ□ fixpoint**, at every index. The node may
have arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrP {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin pSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin pSig.nparams → Expr ζ 0 n} {ms : Fin pSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin pSig.nsorts) → Fin (pSig.nctors s) → Expr ζ 0 n}
    {is : Fin (pSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηP).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηP).block.motiveType ηP ls ps l s)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hp' : E[Γ] ⊢ .recr ηP s ls l ps' ms' mins' is' maj' ≡ .recr ηP s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηP).block.caseFnType ηP ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηP s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρP) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηP).block.caseFnType ηP ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρP) Ep (canonPf E) Γ maj' (.ind ηP s ls ps is)) :
    Real E H (SR hm hi ρP) Ep (canonPf E) Γ (.recr ηP s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hp'.left hres hl0
  have hpf : canonPf E Γ (.recr ηP s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hp'.left hres).not.2 hl0
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain ⟨A, rfl⟩ : ∃ A, ps = ![A] := ⟨ps 0, funext fun i => by fin_cases i; rfl⟩
  have hA : E[Γ] ⊢ A : .sort (.succ .zero) := by
    have h := hps 0
    rw [hp] at h
    exact typed_of_eq h (by nvsimp [Inductive.paramType, Ctx.proj])
  obtain ⟨b, rfl⟩ : ∃ b, is = ![b] := ⟨is 0, funext fun i => by fin_cases i; rfl⟩
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hpf, hL, hEpr]
  change Comp (SR hm hi ρP) _ _ (substl σ (.app (.app (.app recHP (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ
      (.ind ηP 0 Fin.elim0 ![A] ![b]) γ) =
      ⟨1, (SKP hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
        ⟨0, fun _ => den E (MR hm hi ρP) H ν0 Γ b γ⟩)⟩ :=
    decode_P hm hi hsA hHi A b γ rfl
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKP hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
    ⟨0, fun _ => den E (MR hm hi ρP) H ν0 Γ b γ⟩)) y with ht
  have hyt : (MR hm hi ρP).enc _ y =
      (MR hm hi ρP).enc ⟨1, (SKP hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
        ⟨0, fun _ => den E (MR hm hi ρP) H ν0 Γ b γ⟩)⟩
        (((SKP hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ)
          ⟨0, fun _ => den E (MR hm hi ρP) H ν0 Γ b γ⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RPt hm hi t w := (hWP' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : motTyP ηB ηP A l := by
    have h := hms 0; rw [motiveType_P hp A] at h; exact h
  have hZ : Val ρP zv ∧ (SR hm hi ρP).RelO ((MR hm hi ρP).decode
      (den E (MR hm hi ρP) H ν0 Γ (.app (.app (ms 0) (mF ηB)) (mNil ηP A)) γ))
      (den E (MR hm hi ρP) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_nilP hp A, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρP sv ∧ (SR hm hi ρP).RelO ((MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ
      (consTyP ηB ηP A (ms 0)) γ)) (den E (MR hm hi ρP) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_consP hp A, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimP hp hb hm hi hsA hE₀ hb₀ HS₀ hWP' hE HS hHc hHi htgt0 hdB hΓ hl0 hA hmt hγ
    (minsv := fun s c => den E (MR hm hi ρP) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixP_app hZv.2 hSv.2 (ev_headP hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hvv : den E (MR hm hi ρP) H ν0 Γ (.recr ηP 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρP) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hp' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqP hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρP) H ν0 Γ ((![A] : Fin 1 → Expr ζ 0 n) p) γ) =
      fun _ => den E (MR hm hi ρP) H ν0 Γ A γ := funext fun i => by fin_cases i; rfl
    have e3 : (fun i => den E (MR hm hi ρP) H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) =
      fun _ => den E (MR hm hi ρP) H ν0 Γ b γ := funext fun i => by fin_cases i; rfl
    simp only [e1, e2, e3]
    exact Block.recrVal_treeVal (level_p Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρP).decode (den E (MR hm hi ρP) H ν0 Γ
      (Inductive.motiveResult (ms 0) ![b] maj) γ) =
      (MR hm hi ρP).decode ((MR hm hi ρP).app ((MR hm hi ρP).app
        (den E (MR hm hi ρP) H ν0 Γ (ms 0) γ) (den E (MR hm hi ρP) H ν0 Γ b γ))
        (Block.treeVal E₀ (MR hm hi ρP) H₀ (pBlock ηB₀) Fin.elim0
        (fun _ => den E (MR hm hi ρP) H ν0 Γ A γ) (SKP hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqP hm hi hsA t]
    rfl
  unfold Comp
  rw [hvv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.PV
