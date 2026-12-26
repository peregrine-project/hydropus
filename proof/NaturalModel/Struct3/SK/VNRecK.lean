import NaturalModel.Struct3.SK.VNRec

/-!
# The recursor of `Vec` realised

Typings under the binders of the minor premise of `cons` (`k : Nat`, `a : A`, `v : Vec A k`, `ih`),
the claim along trees (the unfolded λ□ fixpoint applied to a realizer of a tree realises the value
of the recursor at the tree, at the motive applied to the tree's index and value; the index of
`cons k a v` is the value of `succ k`, computed in the prefix), and `real_recrVn` (as `PRecK.lean`
for `VecB`).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)} {ηV : Head ζ (.inductive vnSig)}
  (hp : (E.get ηV).block = vnBlock ηN) (hn : (E.get ηN).block = nBlock)

/-- The motive type `(b : B) → VecB A b → Sort l`. -/
abbrev motTyV (ηN : Head ζ (.inductive nSig)) (ηV : Head ζ (.inductive vnSig)) {n : Nat}
    (A : Expr ζ 0 n) (l : Level 0) : Expr ζ 0 n :=
  .forallE (mN ηN) (.forallE (mV ηV A.wk (.var (Fin.last n))) (.sort l))

theorem mV_wk {n : Nat} (A b : Expr ζ 0 n) : (mV ηV A b).wk = mV ηV A.wk b.wk := by
  simp [mV, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff]

theorem motTyV_wk {n : Nat} (A : Expr ζ 0 n) (l : Level 0) :
    (motTyV ηN ηV A l).wk = motTyV ηN ηV A.wk l := by
  unfold motTyV
  rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_forallE (Nat.le_succ n)]
  simp only [mV, mN, Expr.wkFrom_ind]
  congr 3
  all_goals first
    | (funext i; exact i.elim0)
    | (funext i; fin_cases i; exact Expr.wk_wkFrom (Nat.le_refl n) A)
    | (funext i; fin_cases i; simp [Ren.wkFrom])

include hp hn in
/-- A motive applied to an index. -/
theorem motAppV_typed {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok) {A m b : Expr ζ 0 n}
    {l : Level 0} (hA : E[Δ] ⊢ A : .sort (.succ .zero)) (hm : E[Δ] ⊢ m : motTyV ηN ηV A l)
    (hbv : E[Δ] ⊢ b : mN ηN) :
    E[Δ] ⊢ .app m b : .forallE (mV ηV A b) (.sort l) := by
  have hBt : E[Δ] ⊢ mN ηN : .sort (.succ .zero) := indN_typed hn
  have hVt : E[Δ.snoc (mN ηN)] ⊢ (.forallE (mV ηV A.wk (.var (Fin.last n))) (.sort l) :
      Expr ζ 0 (n + 1)) : .sort (.imax (.succ .zero) l.succ) := by
    have hv0 : E[Δ.snoc (mN ηN)] ⊢ (.var (Fin.last n) : Expr ζ 0 (n + 1)) : mN ηN := by
      refine EraseProof.Test.NV1.var_of_get (hΔ.snoc ⟨_, hBt⟩) (Fin.last n) ?_
      simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]
    have hI := indV_typed hp (hA.wk (mN ηN)) hv0
    exact .forallEDF hI .sortDF .sortDF
  have hinst : (Expr.forallE (mV ηV A.wk (.var (Fin.last n))) (.sort l) :
      Expr ζ 0 (n + 1)).inst b = .forallE (mV ηV A b) (.sort l) := by
    simp [Expr.inst, Expr.subst, mV, funext_iff]
    exact Expr.inst_wk A b
  have h := Defeq.appDF hBt hVt hm hbv
    (by rw [hinst]; exact .forallEDF (indV_typed hp hA hbv) .sortDF .sortDF)
  rw [hinst] at h
  exact h

/-! ## Typings under the binders of the minor of `cons` -/

section Typings

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A m : Expr ζ 0 n} {l : Level 0}
  (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hm : E[Γ] ⊢ m : motTyV ηN ηV A l)
include hp hn hΓ hA hm

abbrev ΓP1 (ηN : Head ζ (.inductive nSig)) (Γ : Ctx ζ 0 0 n) : Ctx ζ 0 0 (n + 1) :=
  Γ.snoc (mN ηN)
abbrev ΓP2 (ηN : Head ζ (.inductive nSig)) (Γ : Ctx ζ 0 0 n) (A : Expr ζ 0 n) :
    Ctx ζ 0 0 (n + 2) := (ΓP1 ηN Γ).snoc A.wk
abbrev ΓP3 (ηN : Head ζ (.inductive nSig)) (ηV : Head ζ (.inductive vnSig)) (Γ : Ctx ζ 0 0 n)
    (A : Expr ζ 0 n) : Ctx ζ 0 0 (n + 3) :=
  (ΓP2 ηN Γ A).snoc (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
abbrev ihP (m : Expr ζ 0 n) : Expr ζ 0 (n + 3) :=
  .app (.app m.wk.wk.wk (.var ⟨n, by omega⟩)) (.var ⟨n + 2, by omega⟩)
abbrev ΓP4 (ηN : Head ζ (.inductive nSig)) (ηV : Head ζ (.inductive vnSig)) (Γ : Ctx ζ 0 0 n)
    (A m : Expr ζ 0 n) : Ctx ζ 0 0 (n + 4) := (ΓP3 ηN ηV Γ A).snoc (ihP m)
abbrev codP (ηN : Head ζ (.inductive nSig)) (ηV : Head ζ (.inductive vnSig)) (A m : Expr ζ 0 n) :
    Expr ζ 0 (n + 4) :=
  .app (.app m.wk.wk.wk.wk (mS ηN (.var ⟨n, by omega⟩)))
    (mVCons ηV A.wk.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩) (.var ⟨n + 2, by omega⟩))

omit hp hm in
theorem hΓP1 : E[ΓP1 ηN Γ] ⊢ ok := hΓ.snoc ⟨_, indN_typed hn⟩

omit hp hm in
theorem hA1P : E[ΓP1 ηN Γ] ⊢ A.wk : .sort (.succ .zero) := hA.wk (mN ηN)

omit hp hm in
theorem hΓP2 : E[ΓP2 ηN Γ A] ⊢ ok := (hΓP1 hn hΓ hA).snoc ⟨_, hA1P hn hΓ hA⟩

omit hp hm in
theorem hA2P : E[ΓP2 ηN Γ A] ⊢ A.wk.wk : .sort (.succ .zero) := (hA1P hn hΓ hA).wk A.wk

omit hp hm in
theorem varB2P_typed : E[ΓP2 ηN Γ A] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 2)) : mN ηN := by
  refine EraseProof.Test.NV1.var_of_get (hΓP2 hn hΓ hA) _ ?_
  simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]

omit hm in
theorem hP2 : E[ΓP2 ηN Γ A] ⊢ mV ηV A.wk.wk (.var ⟨n, by omega⟩) : .sort (.succ .zero) :=
  indV_typed hp (hA2P hn hΓ hA) (varB2P_typed hn hΓ hA)

omit hm in
theorem hΓP3 : E[ΓP3 ηN ηV Γ A] ⊢ ok := (hΓP2 hn hΓ hA).snoc ⟨_, hP2 hp hn hΓ hA⟩

omit hm in
theorem hA3P : E[ΓP3 ηN ηV Γ A] ⊢ A.wk.wk.wk : .sort (.succ .zero) :=
  (hA2P hn hΓ hA).wk _

omit hm in
theorem varB3P_typed : E[ΓP3 ηN ηV Γ A] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 3)) : mN ηN := by
  refine EraseProof.Test.NV1.var_of_get (hΓP3 hp hn hΓ hA) _ ?_
  simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]

omit hm in
theorem varV3P_typed : E[ΓP3 ηN ηV Γ A] ⊢ (.var ⟨n + 2, by omega⟩ : Expr ζ 0 (n + 3)) :
    mV ηV A.wk.wk.wk (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓP3 hp hn hΓ hA) _ ?_
  simp only [Ctx.get]
  rw [mV_wk]
  simp [Expr.wk, Expr.wkFrom]

theorem ihP_typed : E[ΓP3 ηN ηV Γ A] ⊢ ihP m : .sort l := by
  have hm3 : E[ΓP3 ηN ηV Γ A] ⊢ m.wk.wk.wk : motTyV ηN ηV A.wk.wk.wk l := by
    have h := ((hm.wk (mN ηN)).wk A.wk).wk (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
    rwa [motTyV_wk, motTyV_wk, motTyV_wk] at h
  have h1 := motAppV_typed hp hn (hΓP3 hp hn hΓ hA) (hA3P hp hn hΓ hA) hm3
    (varB3P_typed hp hn hΓ hA)
  have h := Defeq.appDF (indV_typed hp (hA3P hp hn hΓ hA) (varB3P_typed hp hn hΓ hA)) .sortDF h1
    (varV3P_typed hp hn hΓ hA) (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem hΓP4 : E[ΓP4 ηN ηV Γ A m] ⊢ ok := (hΓP3 hp hn hΓ hA).snoc ⟨_, ihP_typed hp hn hΓ hA hm⟩

theorem hA4P : E[ΓP4 ηN ηV Γ A m] ⊢ A.wk.wk.wk.wk : .sort (.succ .zero) :=
  (hA3P hp hn hΓ hA).wk _

theorem varB4P_typed : E[ΓP4 ηN ηV Γ A m] ⊢ (.var ⟨n, by omega⟩ : Expr ζ 0 (n + 4)) : mN ηN := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hn hΓ hA hm) _ ?_
  simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]

theorem varA4P_typed : E[ΓP4 ηN ηV Γ A m] ⊢ (.var ⟨n + 1, by omega⟩ : Expr ζ 0 (n + 4)) :
    A.wk.wk.wk.wk := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hn hΓ hA hm) _ ?_
  simp [Ctx.get]

theorem varV4P_typed : E[ΓP4 ηN ηV Γ A m] ⊢ (.var ⟨n + 2, by omega⟩ : Expr ζ 0 (n + 4)) :
    mV ηV A.wk.wk.wk.wk (.var ⟨n, by omega⟩) := by
  refine EraseProof.Test.NV1.var_of_get (hΓP4 hp hn hΓ hA hm) _ ?_
  simp [Ctx.get, mV_wk]

theorem codP_typed : E[ΓP4 ηN ηV Γ A m] ⊢ codP ηN ηV A m : .sort l := by
  have hm4 : E[ΓP4 ηN ηV Γ A m] ⊢ m.wk.wk.wk.wk : motTyV ηN ηV A.wk.wk.wk.wk l := by
    have h := (((hm.wk (mN ηN)).wk A.wk).wk (mV ηV A.wk.wk (.var ⟨n, by omega⟩))).wk (ihP m)
    rwa [motTyV_wk, motTyV_wk, motTyV_wk, motTyV_wk] at h
  have hb4 := varB4P_typed hp hn hΓ hA hm
  have h1 := motAppV_typed hp hn (hΓP4 hp hn hΓ hA hm) (hA4P hp hn hΓ hA hm) hm4 (mS_typed hn hb4)
  have hc := cons_typed hp hn (hA4P hp hn hΓ hA hm) hb4 (varA4P_typed hp hn hΓ hA hm)
    (varV4P_typed hp hn hΓ hA hm)
  have h := Defeq.appDF (indV_typed hp (hA4P hp hn hΓ hA hm) (mS_typed hn hb4)) .sortDF h1 hc
    (by simp only [Expr.inst, Expr.subst]; exact .sortDF)
  simpa [Expr.inst, Expr.subst] using h

theorem piP4_typed : E[ΓP3 ηN ηV Γ A] ⊢ .forallE (ihP m) (codP ηN ηV A m) : .sort (.imax l l) :=
  .forallEDF (ihP_typed hp hn hΓ hA hm) (codP_typed hp hn hΓ hA hm) (codP_typed hp hn hΓ hA hm)

theorem piP3_typed : E[ΓP2 ηN Γ A] ⊢ .forallE (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (ihP m) (codP ηN ηV A m)) : .sort (.imax (.succ .zero) (.imax l l)) :=
  .forallEDF (hP2 hp hn hΓ hA) (piP4_typed hp hn hΓ hA hm) (piP4_typed hp hn hΓ hA hm)

theorem piP2_typed : E[ΓP1 ηN Γ] ⊢ .forallE A.wk (.forallE (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (ihP m) (codP ηN ηV A m))) :
    .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax l l))) :=
  .forallEDF (hA1P hn hΓ hA) (piP3_typed hp hn hΓ hA hm) (piP3_typed hp hn hΓ hA hm)

theorem piP1_typed : E[Γ] ⊢ consTyV ηN ηV A m :
    .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero) (.imax l l)))) :=
  .forallEDF (indN_typed hn) (piP2_typed hp hn hΓ hA hm) (piP2_typed hp hn hΓ hA hm)

end Typings

section TreeP

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

theorem treeVal_eqVn {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηN₀ : Head ζ₀ (.inductive nSig)}
    {W : TreeRelK (MR hm hi ρV) LBTerm}
    (hsA : ∀ us pv x, (SKVn hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 1 → (MR hm hi ρV).Obj} {x : IdxSet (MR hm hi ρV) vnSig}
    (t : Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x) :
    Block.treeVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) x t =
      (MR hm hi ρV).enc ⟨1, (SKVn hm hi W).codeK (hsA us pv x)⟩
        (((SKVn hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_vn]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

end TreeP

/-! ## The claim along trees -/

section Claim

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηN₀ : Head ζ₀ (.inductive nSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}
  (hsA : ∀ us pv x, (SKVn hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x))
  (hE₀ : EnvWF E₀) (hn₀ : (E₀.get ηN₀).block = nBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρV) H₀ us)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vnBlock ηN₀) us pv xi t v ↔ RVnt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mZ ηN) γ)
  (hdN : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj},
    den E (MR hm hi ρV) H ν0 Γ (mN ηN) γ =
      den E₀ (MR hm hi ρV) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mN ηN₀) Fin.elim0)
  (hdS : ∀ rv, H.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv =
    H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {A m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hmt : E[Γ] ⊢ m : motTyV ηN ηV A l)
  {γ : Fin n → (MR hm hi ρV).Obj} (hγ : CtxVal E (MR hm hi ρV) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (vnSig.nctors s) → (MR hm hi ρV).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val ρV zv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode
    (den E (MR hm hi ρV) H ν0 Γ (.app (.app m (mZ ηN)) (mVNil ηV A)) γ)) (minsv 0 0) zv)
  (hS : Val ρV sv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
    (consTyV ηN ηV A m) γ)) (minsv 0 1) sv)
include hsA hE₀ hn₀ HS₀ hWV' hE HS hp hn hHc hHi htgt0 hdN hdS hΓ hl0 hA hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `VecB` along trees**: the unfolded λ□ fixpoint applied to a realizer of a
tree realises the value of the recursor at the tree, at the motive applied to the index and the
tree. -/
theorem rec_claimVn :
    ∀ {x : IdxSet (MR hm hi ρV) vnSig}
      (t : Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) x) (v : LBTerm),
      RVnt hm hi t v →
        CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode ((MR hm hi ρV).app
          ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ) (x.2 0))
          (Block.treeVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) (l.eval ν0) minsv x t))
          (.app (fnVn zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (vnBlock (ζ := ζ₀) ηN₀) := vnBlock_wf hn₀
  have hS0 : ∀ k, (vnBlock (ζ := ζ₀) ηN₀).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKVn hm hi W).Small k (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_vn] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKVn hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    have hidx := hfv.2
    intro v hvr
    rcases c with _ | _ | c
    · -- `nil`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hi0 : iv 0 = den E (MR hm hi ρV) H ν0 Γ (mZ ηN) γ :=
        (congrFun hidx 0).symm.trans (congrFun (htgt0 (Γ := Γ) (γ := γ) Fin.elim0 _) 0)
      have hL := htv.trans (show _ = den E (MR hm hi ρV) H ν0 Γ (mVNil ηV A) γ by
        rw [mVNil, den_ctor, hHc]
        congr 1
        · funext i; exact i.elim0
        · funext i; fin_cases i; rfl
        · funext i; exact i.elim0
        · funext i; exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, den_app, ← hL, ← hi0] at hZ2
      obtain rfl : v = .construct iidV 0 List.nil := hvr.2.1 rfl
      have hev := ev_fnVn_nil hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `cons`
      obtain ⟨vb, va, vv, rfl, hvb, hva, hrb, hra, hrv⟩ := hvr.2.2 (by simp)
      set b0 := fv ⟨0, by simp⟩ with hb0
      set a0 := fv ⟨1, by simp⟩ with ha0
      have hi1 : iv 0 = H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => b0) :=
        (congrFun hidx 0).symm.trans (congrFun (tgt_consV hm hi Fin.elim0 _ fv) 0)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi ρV) H₀ Fin.elim0 (Block.fieldCtx (vnBlock ηN₀) 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (vnSig.nparams + (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (vnSig.nparams + (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (m := vnSig.nparams + (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields) (n := 0)
            (Fin.append (m := vnSig.nparams) (n := (vnSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
              (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) fv)
            (Fin.elim0 : Fin 0 → (MR hm hi ρV).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by simp at hf; omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKVn hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
          (SKVn hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
            (SKVn hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
          (SKVn hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
            (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
            (SKVn hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hvv := rvnt_val hm hi _ (hrv ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hsrc2 : (Block.src E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 = fun _ => b0 :=
        src_consV hm hi Fin.elim0 _ iv hc fv hfv _
      have hB0 : (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ (mN ηN) γ))
          b0 vb := by
        rw [hdN]; exact hrb
      have hγ1 : CtxVal E (MR hm hi ρV) H ν0 (ΓP1 ηN Γ)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi ρV).relO_mem hB0⟩
      have hdA1 : den E (MR hm hi ρV) H ν0 (ΓP1 ηN Γ) A.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) = den E (MR hm hi ρV) H ν0 Γ A γ :=
        den_wk hE hΓ (s := mN ηN) ⟨_, indN_typed hn⟩ hA γ b0
      have hA0 : (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 (ΓP1 ηN Γ) A.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0))) a0 va := by
        rw [hdA1]; exact hra
      have hγ2 : CtxVal E (MR hm hi ρV) H ν0 (ΓP2 ηN Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) :=
        ctxVal_init.2 ⟨hγ1, (SR hm hi ρV).relO_mem hA0⟩
      have hdA2 : den E (MR hm hi ρV) H ν0 (ΓP2 ηN Γ A) A.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) =
          den E (MR hm hi ρV) H ν0 Γ A γ := by
        rw [den_wk hE (hΓP1 hn hΓ hA) (s := A.wk) ⟨_, hA1P hn hΓ hA⟩ (hA1P hn hΓ hA), hdA1]
      have hrT : (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 (ΓP2 ηN Γ A)
          (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0))) T vv := by
        have hiv : (fun _ => den E (MR hm hi ρV) H ν0 (ΓP2 ηN Γ A) (.var ⟨n, by omega⟩)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0)) =
            (Block.src E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
              (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) ⟨0, iv⟩
              ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 := by
          rw [hsrc2]
          funext i
          simp [den_var, Fin.snoc, b0]
        rw [decode_V hm hi hsA hHi _ _ _ hiv]
        simp only [hdA2]
        rw [hT, treeVal_eqVn hm hi hsA]
        exact (SR hm hi ρV).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWV' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrv _)))
      have hγ3 : CtxVal E (MR hm hi ρV) H ν0 (ΓP3 ηN ηV Γ A)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) :=
        ctxVal_init.2 ⟨hγ2, (SR hm hi ρV).relO_mem hrT⟩
      have hm1 := hmt.wk (mN ηN)
      have hm2 := hm1.wk A.wk
      have hm3 := hm2.wk (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
      have hdm3 : den E (MR hm hi ρV) H ν0 (ΓP3 ηN ηV Γ A) m.wk.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) =
          den E (MR hm hi ρV) H ν0 Γ m γ := by
        rw [den_wk hE (hΓP2 hn hΓ hA) (s := mV ηV A.wk.wk (.var ⟨n, by omega⟩))
            ⟨_, hP2 hp hn hΓ hA⟩ hm2,
          den_wk hE (hΓP1 hn hΓ hA) (s := A.wk) ⟨_, hA1P hn hΓ hA⟩ hm1,
          den_wk hE hΓ (s := mN ηN) ⟨_, indN_typed hn⟩ hmt]
      have hdI : den E (MR hm hi ρV) H ν0 (ΓP3 ηN ηV Γ A) (ihP m)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) =
          (MR hm hi ρV).app ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ) b0) T := by
        simp only [ihP, den_app]
        rw [hdm3, den_var, den_var]
        congr 1
        · congr 1
          simp [Fin.snoc, b0]
        · simp [Fin.snoc, T]
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ vv (hrv _)
      rw [show (Block.src E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
          (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) ⟨0, iv⟩
          ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2 0 = b0 from congrFun hsrc2 0] at CI
      have CI' := compR_fwd (fun r hr => ev_fixVn_app hzc hsc (.atom rfl) hvv.1.1 hr) CI
      have hl1 : (Level.imax (.succ .zero) (Level.imax (.succ .zero) (Level.imax l l))).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0))
      have hl2 : (Level.imax (.succ .zero) (Level.imax l l)).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]
        exact ModelCore.imax_ne_zero (ModelCore.imax_ne_zero hl0)
      have hl3 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi ρV) hE HS hΓ (indN_typed hn)
        (piP2_typed hp hn hΓ hA hmt) hl1 hγ hS.2 hvb hB0
      have D2 : CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H ν0 (ΓP2 ηN Γ A) (.forallE (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
            (.forallE (ihP m) (codP ηN ηV A m)))
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0)))
          ((MR hm hi ρV).app ((MR hm hi ρV).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0))
          (.app (.app sv vb) va) := by
        refine compR_app ρV C1.1 ⟨va, hva.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hva.1.1
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        exact comp_app_val (S := SR hm hi ρV) hE HS (hΓP1 hn hΓ hA) (hA1P hn hΓ hA)
          (piP3_typed hp hn hΓ hA hmt) hl2 hγ1 hrf hva hA0
      have D3 : CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H ν0 (ΓP3 ηN ηV Γ A) (.forallE (ihP m) (codP ηN ηV A m))
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T)))
          ((MR hm hi ρV).app ((MR hm hi ρV).app ((MR hm hi ρV).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0) T))
          (.app (.app (.app sv vb) va) vv) := by
        refine compR_app ρV D2.1 ⟨vv, hvv.1.1⟩ (fun wf wt' hwf hwt' => ?_)
        obtain rfl := Test.LBEval.deterministic hwt' hvv.1.1
        obtain ⟨-, hrf⟩ := D2.2 wf hwf
        exact comp_app_val (S := SR hm hi ρV) hE HS (hΓP2 hn hΓ hA) (hP2 hp hn hΓ hA)
          (piP4_typed hp hn hΓ hA hmt) hl3 hγ2 hrf hvv hrT
      have D4 : CompR ρV ((SR hm hi ρV).RelO ((MR hm hi ρV).decode
          (den E (MR hm hi ρV) H ν0 (ΓP4 ηN ηV Γ A m) (codP ηN ηV A m)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
                (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) IH)))
          ((MR hm hi ρV).app ((MR hm hi ρV).app ((MR hm hi ρV).app
            ((MR hm hi ρV).app (minsv 0 ⟨0 + 1, hc⟩) b0) a0) T) IH))
          (.app (.app (.app (.app sv vb) va) vv) (.app (fixVn zv sv) vv)) := by
        refine compR_app ρV D3.1 CI'.1 (fun wf wI hwf hwI => ?_)
        obtain ⟨-, hrf⟩ := D3.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        refine comp_app_val (S := SR hm hi ρV) hE HS (hΓP3 hp hn hΓ hA) (ihP_typed hp hn hΓ hA hmt)
          (codP_typed hp hn hΓ hA hmt) hl0 hγ3 hrf hvI ?_
        rw [hdI, hT, hIH]
        exact hrI
      have hdA4 : den E (MR hm hi ρV) H ν0 (ΓP4 ηN ηV Γ A m) A.wk.wk.wk.wk
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) IH) =
          den E (MR hm hi ρV) H ν0 Γ A γ := by
        rw [den_wk hE (hΓP3 hp hn hΓ hA) (s := ihP m) ⟨_, ihP_typed hp hn hΓ hA hmt⟩
            (hA3P hp hn hΓ hA),
          den_wk hE (hΓP2 hn hΓ hA) (s := mV ηV A.wk.wk (.var ⟨n, by omega⟩))
            ⟨_, hP2 hp hn hΓ hA⟩ (hA2P hn hΓ hA), hdA2]
      have hdC : den E (MR hm hi ρV) H ν0 (ΓP4 ηN ηV Γ A m) (codP ηN ηV A m)
          (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj)
              (Fin.snoc (α := fun _ => (MR hm hi ρV).Obj) γ b0) a0) T) IH) =
          (MR hm hi ρV).app ((MR hm hi ρV).app (den E (MR hm hi ρV) H ν0 Γ m γ)
              (H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => b0)))
            (Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
              (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) 0
              ⟨0 + 1, hc⟩ fv
              (Block.recFieldVals E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
                (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
                (SKVn hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, fv, hfv⟩ ch)) := by
        simp only [codP, den_app, mVCons, mS, den_ctor]
        rw [den_wk hE (hΓP3 hp hn hΓ hA) (s := ihP m) ⟨_, ihP_typed hp hn hΓ hA hmt⟩ hm3, hdm3, hHc]
        congr 1
        · congr 1
          have e : ∀ (f1 : Fin 0 → ℕ) (f2 f3 : Fin 0 → (MR hm hi ρV).Obj)
              (f4 : Fin 1 → (MR hm hi ρV).Obj), f4 = (fun _ => b0) →
              H.ctor ηN 0 1 f1 f2 f3 f4 = H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0
                (fun _ => b0) := by
            intro f1 f2 f3 f4 h4
            obtain rfl : f1 = Fin.elim0 := funext fun i => i.elim0
            obtain rfl : f2 = Fin.elim0 := funext fun i => i.elim0
            obtain rfl : f3 = Fin.elim0 := funext fun i => i.elim0
            subst h4
            exact hdS _
          refine e _ _ _ _ ?_
          funext j
          fin_cases j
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
      refine compR_fwd (fun r hr => ev_fnVn_cons hzc hsc hvb.1 hvb.2 hva.1 hva.2 hvv.1 hvv.2 hr) ?_
      refine compR_mono ρV (fun w hw => ?_) D4
      rw [hdC] at hw
      rw [htv, show (⟨0, iv⟩ : IdxSet (MR hm hi ρV) vnSig).2 0 = _ from hi1]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end Claim

section Recr

universe u

open NaturalModel.Struct3.BlockKB (MR SR)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρV)} {ηN₀ : Head ζ₀ (.inductive nSig)}
  {W : TreeRelK (MR hm hi ρV) LBTerm}
  (hsA : ∀ us pv x, (SKVn hm hi W).Small 0 (Block.Tree E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv x))
  (hE₀ : EnvWF E₀) (hn₀ : (E₀.get ηN₀).block = nBlock) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi ρV) H₀ us)
  (hWV' : ∀ us pv xi t v, W E₀ H₀ (vnBlock ηN₀) us pv xi t v ↔ RVnt hm hi t v)
  {H : HeadSem ζ (MR hm hi ρV)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρV) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηV s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηV 0 us pv iv =
    Block.indVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv (SKVn hm hi W) 0 iv)
  (htgt0 : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj} us pv,
    Block.tgt E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) us pv 0 0 Fin.elim0 =
      fun _ => den E (MR hm hi ρV) H ν0 Γ (mZ ηN) γ)
  (hdN : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρV).Obj},
    den E (MR hm hi ρV) H ν0 Γ (mN ηN) γ =
      den E₀ (MR hm hi ρV) H₀ Fin.elim0 (Ctx.nil : Ctx ζ₀ 0 0 0) (mN ηN₀) Fin.elim0)
  (hdS : ∀ rv, H.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv =
    H₀.ctor ηN₀ 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηV 0 us u pv mv mins iv maj =
    recrVal (SKVn hm hi W) ζ₀ E₀ H₀ vnSig (vnBlock ηN₀) 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηV s ms m = mkApps recHVn (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ hn₀ HS₀ hWV' hE HS hp hn hHc hHi htgt0 hdN hdS hHr hEpr in
/-- **The recursor of `VecB` is realised by the canonical λ□ fixpoint**, at every index. The node may
have arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrVn {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin vnSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin vnSig.nparams → Expr ζ 0 n} {ms : Fin vnSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin vnSig.nsorts) → Fin (vnSig.nctors s) → Expr ζ 0 n}
    {is : Fin (vnSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηV).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηV).block.motiveType ηV ls ps l s)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hp' : E[Γ] ⊢ .recr ηV s ls l ps' ms' mins' is' maj' ≡ .recr ηV s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηV).block.caseFnType ηV ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηV s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρV) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηV).block.caseFnType ηV ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρV) Ep (canonPf E) Γ maj' (.ind ηV s ls ps is)) :
    Real E H (SR hm hi ρV) Ep (canonPf E) Γ (.recr ηV s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hp'.left hres hl0
  have hpf : canonPf E Γ (.recr ηV s ls l ps' ms' mins' is' maj') = false := by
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
  change Comp (SR hm hi ρV) _ _ (substl σ (.app (.app (.app recHVn (erS Ep (canonPf E) Γ (mins' 0 0)))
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
      (.ind ηV 0 Fin.elim0 ![A] ![b]) γ) =
      ⟨1, (SKVn hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
        ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)⟩ :=
    decode_V hm hi hsA hHi A b γ rfl
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKVn hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
    ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)) y with ht
  have hyt : (MR hm hi ρV).enc _ y =
      (MR hm hi ρV).enc ⟨1, (SKVn hm hi W).codeK (hsA Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
        ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)⟩
        (((SKVn hm hi W).codeKEquiv (hsA Fin.elim0 (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ)
          ⟨0, fun _ => den E (MR hm hi ρV) H ν0 Γ b γ⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RVnt hm hi t w := (hWV' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : motTyV ηN ηV A l := by
    have h := hms 0; rw [motiveType_V hp A] at h; exact h
  have hZ : Val ρV zv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode
      (den E (MR hm hi ρV) H ν0 Γ (.app (.app (ms 0) (mZ ηN)) (mVNil ηV A)) γ))
      (den E (MR hm hi ρV) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_nilV hp A, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val ρV sv ∧ (SR hm hi ρV).RelO ((MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
      (consTyV ηN ηV A (ms 0)) γ)) (den E (MR hm hi ρV) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_consV hp A, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimVn hp hn hm hi hsA hE₀ hn₀ HS₀ hWV' hE HS hHc hHi htgt0 hdN hdS hΓ hl0 hA hmt hγ
    (minsv := fun s c => den E (MR hm hi ρV) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixVn_app hZv.2 hSv.2 (ev_headVn hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hvv : den E (MR hm hi ρV) H ν0 Γ (.recr ηV 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρV) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hp' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqVn hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e2 : (fun p => den E (MR hm hi ρV) H ν0 Γ ((![A] : Fin 1 → Expr ζ 0 n) p) γ) =
      fun _ => den E (MR hm hi ρV) H ν0 Γ A γ := funext fun i => by fin_cases i; rfl
    have e3 : (fun i => den E (MR hm hi ρV) H ν0 Γ ((![b] : Fin 1 → Expr ζ 0 n) i) γ) =
      fun _ => den E (MR hm hi ρV) H ν0 Γ b γ := funext fun i => by fin_cases i; rfl
    simp only [e1, e2, e3]
    exact Block.recrVal_treeVal (level_vn Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi ρV).decode (den E (MR hm hi ρV) H ν0 Γ
      (Inductive.motiveResult (ms 0) ![b] maj) γ) =
      (MR hm hi ρV).decode ((MR hm hi ρV).app ((MR hm hi ρV).app
        (den E (MR hm hi ρV) H ν0 Γ (ms 0) γ) (den E (MR hm hi ρV) H ν0 Γ b γ))
        (Block.treeVal E₀ (MR hm hi ρV) H₀ (vnBlock ηN₀) Fin.elim0
        (fun _ => den E (MR hm hi ρV) H ν0 Γ A γ) (SKVn hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_last, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqVn hm hi hsA t]
    rfl
  unfold Comp
  rw [hvv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.VN
