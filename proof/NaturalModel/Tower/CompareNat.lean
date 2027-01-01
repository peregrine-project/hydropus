import NaturalModel.Tower.CompareFund
import NaturalModel.Tower.NatFam

/-!
# `Nat` in the comparison

* `vnum H η k`: the value of the numeral `k` in any structural model.
* `WC V`: the relation family of the comparison tower. A name `r` realises a tree when the tree is a
  number `k` and `V k r`. For the comparison, `V k r` says that `r` names the value of the numeral `k`
  in every model `N j` (`VN`).
* `relO_natC`: the realizers at `Nat` are the pairs of the value of a numeral `k` and a name `r` with
  `V k r`.
* `natGood_ctor`, `natGood_recr`: the constructors and the recursor of `Nat` respect the relation.
  The recursor needs no computation with trees: at the numeral `k` it is convertible to `k` steps.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.Cmp

open Metalean Metalean.StructSemantics
open EraseProof.Test.NVL (nSig nBlock mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.Struct3 (snd decode_of_typ ν0 AsmStruct RealizerAlg asmTower asmTowerStruct)
open NaturalModel.Struct3.SK (TreeRelK asmSmallKK rel_codeKK recrVal SmallModelK small_tree_of_wf
  block_level_of_pre BlockOK Block.ctorVal Block.indVal Block.treeVal Block.recFieldVals)
open NaturalModel.Struct3.SK.NT (Num natLitM_zero natLitM_succ natLit_typed)
open NaturalModel.Struct3.NatK (caseFnType_zeroG caseFnType_succG motiveType_G)
open EraseProof (natLitM)

universe u v w

/-! ## The value of a numeral -/

section num

variable {ζ : Sigs} {E : Env ζ}

/-- The value of the numeral `k`. -/
noncomputable def vnum {S : StructModel.{u}} (H : HeadSem ζ S) (η : Head ζ (.inductive nSig)) :
    ℕ → S.Obj
  | 0 => H.ctor η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  | k + 1 => H.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 fun _ => vnum H η k

variable {S : StructModel.{u}} {H : HeadSem ζ S} {η : Head ζ (.inductive nSig)} {n : ℕ}
  {Γ : Ctx ζ 0 0 n} {γ : Fin n → S.Obj}

theorem den_ctor0 (ls : Fin 0 → Level 0) (ps fds rs : Fin 0 → Expr ζ 0 n) :
    den E S H ν0 Γ (.ctor η 0 0 ls ps fds rs) γ = vnum H η 0 := by
  rw [den_ctor, vnum]
  congr 1 <;> funext i <;> exact (show Fin 0 from i).elim0

theorem den_ctor1 (ls : Fin 0 → Level 0) (ps fds : Fin 0 → Expr ζ 0 n) (rs : Fin 1 → Expr ζ 0 n)
    {k : ℕ} (h : den E S H ν0 Γ (rs 0) γ = vnum H η k) :
    den E S H ν0 Γ (.ctor η 0 1 ls ps fds rs) γ = vnum H η (k + 1) := by
  rw [den_ctor, vnum]
  congr 1
  · funext i; exact (show Fin 0 from i).elim0
  · funext i; exact (show Fin 0 from i).elim0
  · funext i; exact (show Fin 0 from i).elim0
  · funext i
    exact (congrArg (fun j : Fin 1 => den E S H ν0 Γ (rs j) γ)
      (Subsingleton.elim (α := Fin 1) i 0)).trans h

theorem den_lit : ∀ k, den E S H ν0 Γ (natLitM η k) γ = vnum H η k
  | 0 => by rw [natLitM_zero]; exact den_ctor0 _ _ _ _
  | k + 1 => by rw [natLitM_succ]; exact den_ctor1 _ _ _ _ (den_lit k)

theorem succ_subst {m m' : ℕ} (σ : Subst ζ 0 m m') (rs : Fin 1 → Expr ζ 0 m) :
    (Expr.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 rs).subst σ = mS η ((rs 0).subst σ) := by
  rw [mS, Expr.subst]
  congr 1 <;> funext i
  · exact i.elim0
  · exact i.elim0
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- The type of the successor case after its first argument. -/
theorem succCase_inst (m a : Expr ζ 0 n) :
    (Expr.forallE (m.wk.app (.var (Fin.last n))) (m.wk.wk.app (.ctor η 0 1 Fin.elim0 Fin.elim0
      Fin.elim0 fun _ => .var (Fin.last n).castSucc))).inst a =
      .forallE (.app m a) (.app m.wk (mS η a).wk) := by
  have hs : (mS η a).wk = mS η a.wk := by
    rw [← Expr.subst_wk, ← Expr.subst_wk]; exact succ_subst _ _
  rw [hs]
  simp [Expr.inst, Expr.subst, succ_subst]
  refine ⟨Expr.inst_wk _ _, congrArg Expr.wk (Expr.inst_wk _ _), ?_⟩
  rw [mS]
  congr 1 <;> funext i
  · exact i.elim0
  · exact i.elim0
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem ind_mN (ls : Fin 0 → Level 0) (ps is : Fin 0 → Expr ζ 0 n) :
    (.ind η 0 ls ps is : Expr ζ 0 n) = mN η := by
  unfold mN
  congr 1 <;> funext i <;> exact i.elim0

end num

/-! ## The realizers at `Nat` -/

section tower

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {Λ : Type}
  (hΛ : Cardinal.lift.{u} (Cardinal.mk Λ) < κ 0) (P : RealizerAlg.{u} Λ)

/-- **The relation family of the comparison tower.** -/
def WC (V : ℕ → Λ → Prop) : TreeRelK (asmTower κ hm hi hΛ P) Λ :=
  fun {_} _ _ {_} _ _ _ _ t r => ∃ k, V k r ∧ Num t k

variable {W : TreeRelK (asmTower κ hm hi hΛ P) Λ} {ζ₀ : Sigs} {E₀ : Env ζ₀}
  {H₀ : HeadSem ζ₀ (asmTower κ hm hi hΛ P)} {I₀ : Inductive ζ₀ nSig}
  (hlev : ∀ us : Fin 0 → ℕ, I₀.level.eval us = 0 + 1)
  (hsA : ∀ us pv x, (asmSmallKK hm hi hΛ P W).Small 0
    (Block.Tree E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv x))
  {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (asmTower κ hm hi hΛ P)} {η : Head ζ (.inductive nSig)}
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv (asmSmallKK hm hi hΛ P W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind η 0 us pv iv =
    Block.indVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv (asmSmallKK hm hi hΛ P W) 0 iv)

theorem idxC {M : StructModel.{u}} (x : IdxSet M nSig) : x = ⟨0, Fin.elim0⟩ := by
  obtain ⟨s, iv⟩ := x
  obtain rfl : s = 0 := Subsingleton.elim _ _
  congr
  funext i; exact i.elim0

/-- `o` is the value of a tree with the number `k`. -/
def NumV (o : (asmTower κ hm hi hΛ P).Obj) (k : ℕ) : Prop :=
  ∃ (x : _) (y : (asmTower κ hm hi hΛ P).Elt
      ⟨1, (asmSmallKK hm hi hΛ P W).codeK (hsA Fin.elim0 Fin.elim0 x)⟩),
    (asmTower κ hm hi hΛ P).enc _ y = o ∧
      Num ((asmSmallKK hm hi hΛ P W).codeKEquiv (hsA Fin.elim0 Fin.elim0 x) y) k

include hlev hHi in
/-- The value of `Nat`, in every context. -/
theorem decode_NC {n : ℕ} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (asmTower κ hm hi hΛ P).Obj)
    (x : IdxSet (asmTower κ hm hi hΛ P) nSig) :
    (asmTower κ hm hi hΛ P).decode (den E (asmTower κ hm hi hΛ P) H ν0 Γ (mN η) γ) =
      ⟨1, (asmSmallKK hm hi hΛ P W).codeK (hsA Fin.elim0 Fin.elim0 x)⟩ := by
  obtain rfl := idxC x
  simp only [mN, den_ind]
  rw [hHi]
  unfold NaturalModel.Struct3.SK.Block.indVal
  rw [hlev]
  dsimp only
  rw [dif_pos (hsA _ _ _), (asmTower κ hm hi hΛ P).decode_tyVal]
  congr 3 <;> first | (funext i; exact i.elim0) | skip

variable (hE : EnvWF E) (HS : HeadSound E (asmTower κ hm hi hΛ P) H ν0)
  (hn : (E.get η).block = nBlock)

include hlev hsA hHc hE HS hn in
/-- **The value of a numeral is the value of its tree.** -/
theorem numV_lit : ∀ k, NumV hm hi hΛ P hsA (vnum H η k) k := by
  have hne : ∀ k, vnum H η k ≠ none := fun k h0 => by
    have hT : E[(.nil : Ctx ζ 0 0 0)] ⊢ mN η : .sort (.succ .zero) := indN_typed hn
    obtain ⟨y, hy⟩ := (snd hE HS .nil (natLit_typed (Γ := .nil) hn k) (γ := Fin.elim0) trivial).2
    rw [den_lit, h0, (asmTower κ hm hi hΛ P).enc_ne_zero
      (by rw [decode_of_typ hE HS .nil hT trivial]; simp)] at hy
    simp at hy
  intro k
  induction k with
  | zero =>
    have h := hne 0
    unfold vnum at h ⊢
    rw [hHc] at h ⊢
    unfold NaturalModel.Struct3.SK.Block.ctorVal at h ⊢
    rw [hlev] at h ⊢
    dsimp only at h ⊢
    rw [dif_pos (hsA _ _)] at h ⊢
    by_cases hc : Block.FieldsOK E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0 0 0
        Fin.elim0 ∧ NaturalModel.Struct3.SK.Block.RecOK E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0
        Fin.elim0 (asmSmallKK hm hi hΛ P W) 0 (fun x => hsA _ _ x) 0 0 Fin.elim0 Fin.elim0
    swap
    · rw [dif_neg hc] at h; exact absurd rfl h
    rw [dif_pos hc]
    refine ⟨_, _, rfl, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨fun _ => rfl, fun h0 => absurd rfl h0⟩
  | succ k ih =>
    have h := hne (k + 1)
    unfold vnum at h ⊢
    rw [hHc] at h ⊢
    unfold NaturalModel.Struct3.SK.Block.ctorVal at h ⊢
    rw [hlev] at h ⊢
    dsimp only at h ⊢
    rw [dif_pos (hsA _ _)] at h ⊢
    by_cases hc : Block.FieldsOK E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0 0 1
        Fin.elim0 ∧ NaturalModel.Struct3.SK.Block.RecOK E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0
        Fin.elim0 (asmSmallKK hm hi hΛ P W) 0 (fun x => hsA _ _ x) 0 1 Fin.elim0
        (fun _ => vnum H η k)
    swap
    · rw [dif_neg hc] at h; exact absurd rfl h
    rw [dif_pos hc]
    refine ⟨_, _, rfl, ?_⟩
    rw [Equiv.apply_symm_apply]
    refine ⟨fun h0 => by simp at h0, fun _ => ⟨k, rfl, fun p => ?_⟩⟩
    obtain ⟨x, y, hy, hk⟩ := ih
    have tr : ∀ {x1 x2 : IdxSet (asmTower κ hm hi hΛ P) nSig} (hx : x1 = x2)
        (y1 : (asmTower κ hm hi hΛ P).Elt ⟨1, (asmSmallKK hm hi hΛ P W).codeK (hsA _ _ x1)⟩)
        (y2 : (asmTower κ hm hi hΛ P).Elt ⟨1, (asmSmallKK hm hi hΛ P W).codeK (hsA _ _ x2)⟩),
        (asmTower κ hm hi hΛ P).enc _ y1 = (asmTower κ hm hi hΛ P).enc _ y2 →
        Num ((asmSmallKK hm hi hΛ P W).codeKEquiv (hsA Fin.elim0 Fin.elim0 x1) y1) k →
          Num ((asmSmallKK hm hi hΛ P W).codeKEquiv (hsA Fin.elim0 Fin.elim0 x2) y2) k := by
      intro x1 x2 hx y1 y2 hy
      subst hx
      obtain rfl := (asmTower κ hm hi hΛ P).enc_inj _ hy
      exact id
    refine tr ((idxC x).trans (idxC _).symm) y _ ?_ hk
    rw [hy]
    erw [StructModel.enc_toElt]
    rcases p with ⟨f, tv, htv⟩
    fin_cases f
    rfl

variable (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ I₀)
  (HS₀ : ∀ us : Param 0 → ℕ, HeadSound E₀ (asmTower κ hm hi hΛ P) H₀ us)

/-- A telescope of length zero. -/
theorem ctx_append_zero {ζ' : Sigs} {ℓ m : ℕ} {Δ : Ctx ζ' ℓ 0 m} (Ξ : Ctx ζ' ℓ m (m + 0)) :
    Δ ++ Ξ = Δ := by
  have : ∀ {j : ℕ} (hj : j = m) (Ξ : Ctx ζ' ℓ m j), HEq (Δ ++ Ξ) Δ := by
    intro j hj Ξ
    cases Ξ with
    | nil => exact HEq.rfl
    | snoc Ξ t => exact absurd hj (by have := Ξ.le; omega)
  exact eq_of_heq (this rfl Ξ)

include hE₀ hI₀ HS₀ hHc hlev hsA in
/-- **A tree with the number `k` has the value of the numeral `k`.** -/
theorem treeVal_num {x : IdxSet (asmTower κ hm hi hΛ P) nSig}
    (t : Block.Tree E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0 x) :
    ∀ k : ℕ, Num t k → Block.treeVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0
      (asmSmallKK hm hi hΛ P W) x t = vnum H η k := by
  have hS0 : ∀ k, I₀.level.eval Fin.elim0 = k + 1 → ∀ x, (asmSmallKK hm hi hΛ P W).Small k
      (Block.Tree E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [hlev] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have happ := NaturalModel.Struct3.SK.Block.appChain_recFieldVals
      (S := asmSmallKK hm hi hΛ P W) hE₀ hI₀ (HS₀ _) hS0 ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
    have htv := (NaturalModel.Struct3.SK.Block.ctorVal_recFieldVals
      (S := asmSmallKK hm hi hΛ P W) hS0 ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch happ).symm
    intro k hv
    rcases c with _ | _ | c
    · obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      obtain rfl : k = 0 := hv.1 rfl
      rw [htv, vnum, hHc]
      congr 1 <;> (funext i; exact i.elim0)
    · obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      obtain ⟨k, rfl, hrt⟩ := hv.2 (by simp)
      have hpos : Nonempty (Block.Pos E₀ (asmTower κ hm hi hΛ P) H₀ I₀ Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (asmTower κ hm hi hΛ P) H₀ Fin.elim0 (Block.fieldCtx I₀ 0 ⟨0 + 1, hc⟩ ++
          (_ : Ctx ζ₀ 0 (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (Fin.append (Fin.elim0 : Fin 0 → (asmTower κ hm hi hΛ P).Obj) Fin.elim0)
            (Fin.elim0 : Fin 0 → (asmTower κ hm hi hΛ P).Obj))
        rw [Fin.append_elim0]
        exact (congrArg (fun Δ => CtxVal E₀ (asmTower κ hm hi hΛ P) H₀ Fin.elim0 Δ
          (Fin.append (Fin.elim0 : Fin 0 → (asmTower κ hm hi hΛ P).Obj) Fin.elim0))
          (ctx_append_zero _)).mpr h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by
        have h := hf
        simp at h
        omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hT := (happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).trans
        (ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ k (hrt _))
      rw [htv, vnum, hHc]
      congr 1
      · funext f
        fin_cases f
        exact hT
    · exact absurd hc (by simp)

/-- A tree has at most one number. -/
theorem num_unique {M : StructModel.{u}} {H₀ : HeadSem ζ₀ M} {us : Fin 0 → ℕ} {pv : Fin 0 → M.Obj}
    {x : IdxSet M nSig} (t : Block.Tree E₀ M H₀ I₀ us pv x) :
    ∀ k k' : ℕ, Num t k → Num t k' → k = k' := by
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    intro k k' hv hv'
    rcases c with _ | _ | c
    · rw [hv.1 rfl, hv'.1 rfl]
    · obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      obtain rfl : pv = Fin.elim0 := funext fun i => i.elim0
      obtain ⟨k, rfl, hrt⟩ := hv.2 (by simp)
      obtain ⟨k', rfl, hrt'⟩ := hv'.2 (by simp)
      have hpos : Nonempty (Block.Pos E₀ M H₀ I₀ us Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ M H₀ us (Block.fieldCtx I₀ 0 ⟨0 + 1, hc⟩ ++
          (_ : Ctx ζ₀ 0 (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (Fin.append (Fin.elim0 : Fin 0 → M.Obj) Fin.elim0)
            (Fin.elim0 : Fin 0 → M.Obj))
        rw [Fin.append_elim0]
        exact (congrArg (fun Δ => CtxVal E₀ M H₀ us Δ
          (Fin.append (Fin.elim0 : Fin 0 → M.Obj) Fin.elim0)) (ctx_append_zero _)).mpr h
      obtain ⟨p⟩ := hpos
      rw [ih p k k' (hrt p) (hrt' p)]
    · exact absurd hc (by simp)

omit hE₀ hI₀ HS₀ hHc hHi hlev hsA in
include hE HS hn in
/-- **Different numerals have different values** in every assembly tower. -/
theorem vnum_inj (hok : BlockOK (asmSmallKK hm hi hΛ P W) (recrVal (asmSmallKK hm hi hΛ P W)) E H η)
    {k k' : ℕ} (h : vnum H η k = vnum H η k') : k = k' := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev : ∀ us : Fin 0 → ℕ, I₀.level.eval us = 0 + 1 := fun us => by
    rw [← NaturalModel.Struct3.SK.block_level_of_pre pre, hn]; rfl
  have hsA := fun (us : Fin 0 → ℕ) pv x => small_tree_of_wf (asmSmallKK hm hi hΛ P W)
    (envWF_of_snoc hE₀) (inductiveWF_of_snoc hE₀) (HS₀ us) (hlev us) pv x
  have hHc : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      NaturalModel.Struct3.SK.Block.ctorVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv
        (asmSmallKK hm hi hΛ P W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  obtain ⟨x, y, hy, hk⟩ := numV_lit hm hi hΛ P hlev hsA hHc hE HS hn k
  obtain ⟨x', y', hy', hk'⟩ := numV_lit hm hi hΛ P hlev hsA hHc hE HS hn k'
  obtain rfl := (idxC x).trans (idxC x').symm
  obtain rfl := (asmTower κ hm hi hΛ P).enc_inj _ (hy.trans (h.trans hy'.symm))
  exact num_unique _ k k' hk hk'

variable {V : ℕ → Λ → Prop}

omit hE₀ hI₀ HS₀ hHc hHi hlev hsA in
include hE HS hn in
/-- **The realizers at `Nat`** in the comparison tower. -/
theorem relO_natC (hok : BlockOK (asmSmallKK hm hi hΛ P (WC hm hi hΛ P V))
      (recrVal (asmSmallKK hm hi hΛ P (WC hm hi hΛ P V))) E H η)
    {n : ℕ} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (asmTower κ hm hi hΛ P).Obj)
    {o : (asmTower κ hm hi hΛ P).Obj} {r : Λ} :
    (asmTowerStruct hm hi hΛ P).RelO
      ((asmTower κ hm hi hΛ P).decode (den E (asmTower κ hm hi hΛ P) H ν0 Γ (mN η) γ)) o r ↔
      ∃ k, o = vnum H η k ∧ V k r := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev : ∀ us : Fin 0 → ℕ, I₀.level.eval us = 0 + 1 := fun us => by
    rw [← NaturalModel.Struct3.SK.block_level_of_pre pre, hn]; rfl
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hsA := fun (us : Fin 0 → ℕ) pv x => small_tree_of_wf
    (asmSmallKK hm hi hΛ P (WC hm hi hΛ P V)) hE₀' hI₀ (HS₀ us) (hlev us) pv x
  have hHc : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      NaturalModel.Struct3.SK.Block.ctorVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv
        (asmSmallKK hm hi hΛ P (WC hm hi hΛ P V)) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hHi : ∀ us pv iv, H.ind (Head.here.map pre.sigs) 0 us pv iv =
      NaturalModel.Struct3.SK.Block.indVal E₀ (asmTower κ hm hi hΛ P) H₀ I₀ us pv
        (asmSmallKK hm hi hΛ P (WC hm hi hΛ P V)) 0 iv :=
    fun us pv iv => by rw [hX.ind Head.here]; rfl
  rw [decode_NC hm hi hΛ P hlev hsA hHi γ ⟨0, Fin.elim0⟩]
  constructor
  · rintro ⟨y, rfl, hr⟩
    obtain ⟨k, hV, hk⟩ := (rel_codeKK hm hi hΛ P _ (hsA _ _ _) y r).1 hr
    refine ⟨k, ?_, hV⟩
    rw [← treeVal_num hm hi hΛ P hlev hsA hHc hE₀' hI₀ (fun us => HS₀ us) _ k hk]
    unfold NaturalModel.Struct3.SK.Block.treeVal
    rw [hlev]
    dsimp only
    rw [dif_pos (fun y => hsA _ _ y), Equiv.symm_apply_apply]
  · rintro ⟨k, rfl, hV⟩
    obtain ⟨x, y, hy, hk⟩ := numV_lit hm hi hΛ P hlev hsA hHc hE HS hn k
    obtain rfl := idxC x
    exact ⟨y, hy, (rel_codeKK hm hi hΛ P _ (hsA _ _ _) y r).2 ⟨k, hV, hk⟩⟩

end tower

/-! ## The heads of `Nat` -/

section heads

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {ζ : Sigs} {E : Env ζ} {J : Type v} {N : J → StructModel.{w}} {H₂ : ∀ j, HeadSem ζ (N j)}
  (hull : Hull E N H₂) (hΛ : Cardinal.lift.{u} (Cardinal.mk hull.Λ) < κ 0)

/-- `r` names the value of the numeral `k` in every model. -/
def VN (η : Head ζ (.inductive nSig)) (k : ℕ) (r : hull.Λ) : Prop :=
  ∀ j, hull.val r j = vnum (H₂ j) η k

/-- **The comparison tower**: names of values of the models `N j`. -/
noncomputable abbrev MC : StructModel.{u} := asmTower κ hm hi hΛ (cmpAlg.{u} hull.val)

/-- Its realizability structure. -/
noncomputable abbrev SC : AsmStruct (MC hm hi hull hΛ) (cmpAlg.{u} hull.val) :=
  asmTowerStruct hm hi hΛ (cmpAlg.{u} hull.val)

/-- Its small types: at the trees with the number `k` the names of the numeral `k` of `η`. -/
noncomputable abbrev KC (η : Head ζ (.inductive nSig)) : SmallModelK (MC hm hi hull hΛ) :=
  asmSmallKK hm hi hΛ (cmpAlg.{u} hull.val) (WC hm hi hΛ (cmpAlg.{u} hull.val) (VN hull η))

variable {H₁ : HeadSem ζ (MC hm hi hull hΛ)} {η : Head ζ (.inductive nSig)}
  (hE : EnvWF E) (HS₁ : HeadSound E (MC hm hi hull hΛ) H₁ ν0)
  (HS₂ : ∀ j, HeadSound E (N j) (H₂ j) ν0) (hn : (E.get η).block = nBlock)
  (hok : BlockOK (KC hm hi hull hΛ η) (recrVal (KC hm hi hull hΛ η)) E H₁ η)

omit hE HS₁ HS₂ hn hok in
theorem recField_mN {n : ℕ} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (σ : Subst ζ 0 (nSig.nparams + (nSig.ctors 0 1).nfields) n) (f : Fin 1) :
    (((nBlock : Inductive ζ nSig).ctors 0 1).recursive f).instantiatedType η ls ps σ = mN η := by
  obtain rfl : f = 0 := Subsingleton.elim _ _
  show Expr.ind η 0 ls (fun i => (ps i).wkN 0) _ = _
  exact ind_mN _ _ _

include hE HS₁ hn hok

/-- **The constructors of `Nat` respect the relation.** -/
theorem natGood_ctor : CtorGood E H₁ hull (SC hm hi hull hΛ) η := by
  intro n Γ s c ls ps fds recFds hΓ _ _ hr γ δ hRC r hv
  obtain rfl : s = 0 := Subsingleton.elim _ _
  erw [ind_mN ls ps _]
  refine (relO_natC hm hi hΛ _ hE HS₁ hn hok γ).2 ?_
  match c with
  | ⟨0, _⟩ => exact ⟨0, den_ctor0 _ _ _ _, fun j => (hv j).trans (den_ctor0 _ _ _ _)⟩
  | ⟨1, _⟩ =>
    obtain ⟨r', hr'⟩ := hull.den Γ (recFds (0 : Fin 1)) δ
    have h := hr (0 : Fin 1) γ δ hRC r' hr'
    rw [hn] at h
    erw [recField_mN] at h
    obtain ⟨k, hk, hk'⟩ := (relO_natC hm hi hΛ _ hE HS₁ hn hok γ).1 h
    exact ⟨k + 1, den_ctor1 _ _ _ _ hk,
      fun j => (hv j).trans (den_ctor1 _ _ _ _ ((hr' j).symm.trans (hk' j)))⟩

/-- A numeral satisfies the relation. -/
theorem rt_lit {n : ℕ} {Γ : Ctx ζ 0 0 n} (k : ℕ) :
    RT H₁ hull (SC hm hi hull hΛ) Γ (natLitM η k) (mN η) := fun γ δ _ r hv =>
  (relO_natC hm hi hΛ _ hE HS₁ hn hok γ).2 ⟨k, den_lit k, fun j => (hv j).trans (den_lit k)⟩

omit hE HS₁ hok in
theorem iotaRhs_N1 {n : ℕ} {l : Level 0} (ms : Fin 1 → Expr ζ 0 n)
    (mins : (s : Fin 1) → Fin (nSig.nctors s) → Expr ζ 0 n) (a : Expr ζ 0 n) :
    (E.get η).block.iotaRhs η Fin.elim0 l Fin.elim0 ms mins 0 1 Fin.elim0 ![a] =
      .app (.app (mins 0 1) a) (.recr η 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 a) := by
  rw [hn]
  simp! [Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Expr.apps, Fin.foldl_succ,
    funext_iff]

include HS₂

/-- **The recursor of `Nat` respects the relation.** -/
theorem natGood_recr : RecrGood E H₁ hull (SC hm hi hull hΛ) η := by
  intro n Γ s ls l ps ms mins is maj hΓ hal _ hms hmins _ _ _ ihmins ihmaj
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  have hm0 : E[Γ] ⊢ ms 0 : .forallE (mN η) (.sort l) := by
    have h := hms 0; rw [motiveType_G hn] at h; exact h
  have hty : ∀ k, E[Γ] ⊢ .app (ms 0) (natLitM η k) : .sort l := fun k =>
    Defeq.appDF (indN_typed hn) .sortDF hm0 (natLit_typed hn k) .sortDF
  have hrec : ∀ k, E[Γ] ⊢ .recr η 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (natLitM η k) :
      .app (ms 0) (natLitM η k) := fun k =>
    Defeq.recrDF (is₁ := Fin.elim0) (is₂ := Fin.elim0) hal (fun p => p.elim0) hms hmins
      (fun i => i.elim0) (natLit_typed hn k) (hty k)
  have key : ∀ k, RT H₁ hull (SC hm hi hull hΛ) Γ
      (.recr η 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (natLitM η k))
      (.app (ms 0) (natLitM η k)) := by
    intro k
    induction k with
    | zero =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := l)
        (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 0)
        (is := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0)
      have he : (E.get η).block.iotaRhs η Fin.elim0 l Fin.elim0 ms mins 0 0 Fin.elim0 Fin.elim0 =
          mins 0 0 := by rw [hn]; rfl
      rw [he] at hred
      have h0 := hrec 0
      rw [natLitM_zero] at h0 ⊢
      refine rt_conv_tm hE HS₁ HS₂ hΓ (WHRedS.defeq hE hΓ (.single hred) h0) ?_
      have h := ihmins 0 0
      rwa [caseFnType_zeroG hn] at h
    | succ k ih =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := l)
        (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 1)
        (is := Fin.elim0) (fds := Fin.elim0) (recFds := ![natLitM η k])
      rw [iotaRhs_N1 hn] at hred
      have h0 := hrec (k + 1)
      rw [natLitM_succ] at h0 ⊢
      refine rt_conv_tm hE HS₁ HS₂ hΓ (WHRedS.defeq hE hΓ (.single hred) h0) ?_
      have hf := hmins 0 1
      have ihf := ihmins 0 1
      rw [caseFnType_succG hn] at hf ihf
      have hlit := natLit_typed (Γ := Γ) hn k
      have h1 := rt_app' hE HS₁ HS₂ hΓ hf hlit ihf (rt_lit hm hi hull hΛ hE HS₁ hn hok k)
      obtain ⟨_, hP⟩ := hf.regular
      obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
      have hf1 := Defeq.appDF ht ht' hf hlit (ht'.inst_congr hlit)
      rw [succCase_inst] at h1 hf1
      have h2 := rt_app' hE HS₁ HS₂ hΓ hf1 (hrec k) h1 ih
      have e2 : (Expr.app (ms 0).wk (mS η (natLitM η k)).wk).inst
          (.recr η 0 Fin.elim0 l Fin.elim0 ms mins Fin.elim0 (natLitM η k)) =
          .app (ms 0) (mS η (natLitM η k)) := by
        show Expr.app ((ms 0).wk.inst _) ((mS η (natLitM η k)).wk.inst _) = _
        rw [Expr.inst_wk, Expr.inst_wk]
      rw [e2] at h2
      exact h2
  intro γ δ hRC r hv
  obtain ⟨a, ha⟩ := hull.den Γ maj δ
  obtain ⟨k, hk, hk'⟩ := (relO_natC hm hi hΛ _ hE HS₁ hn hok γ).1 (ihmaj γ δ hRC a ha)
  have h := key k γ δ hRC r fun j => by
    rw [hv j, den_recr, den_recr, den_lit, ← hk' j, ha j]
  show (SC hm hi hull hΛ).RelO ((MC hm hi hull hΛ).decode
    (den E (MC hm hi hull hΛ) H₁ ν0 Γ (.app (ms 0) maj) γ)) _ r
  rw [den_app, den_recr] at h ⊢
  rw [den_lit, ← hk] at h
  exact h

end heads

end NaturalModel.Tower.Cmp
