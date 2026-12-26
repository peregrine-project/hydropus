import EraseProof.TargetFacts
import EraseProof.TargetLift

/-!
# Substitution of open terms on λ□

`subst v j t`: the term `v` (in the context outside the `j` binders crossed) for the index `j` of
`t`, lifted by `j` at each occurrence, with the indices above `j` lowered (MetaRocq's `subst1`).
On a closed `v` it is `csubst` (`subst_closed`). It commutes with the closed substitution
`csubst` of the evaluation (`csubst_subst`), and it preserves closedness (`closedn_subst`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace Middle

mutual
/-- `v` for the index `j`, lifted by the binders crossed. -/
def subst (v : LBTerm) (j : Nat) : LBTerm → LBTerm
  | .box => .box
  | .bvar m => if m = j then lbLift j 0 v else if j < m then .bvar (m - 1) else .bvar m
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (subst v (j + 1) b)
  | .letIn na b b' => .letIn na (subst v j b) (subst v (j + 1) b')
  | .app u w => .app (subst v j u) (subst v j w)
  | .const kn => .const kn
  | .construct i n args => .construct i n (substL v j args)
  | .case ip c brs => .case ip (subst v j c) (substB v j brs)
  | .proj p c => .proj p (subst v j c)
  | .fix defs i => .fix (substD v (j + defs.length) defs) i
  | .prim p => .prim p
/-- `subst` on argument lists. -/
def substL (v : LBTerm) (j : Nat) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => subst v j a :: substL v j as
/-- `subst` on case branches. -/
def substB (v : LBTerm) (j : Nat) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, subst v (j + ns.length) b) :: substB v j bs
/-- `subst` on fixpoint bodies. -/
def substD (v : LBTerm) (j : Nat) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, subst v j b, r⟩ :: substD v j ds
end

theorem length_substD (v : LBTerm) (j : Nat) : ∀ ds : List (@FixDef LBTerm),
    (substD v j ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [substD, length_substD v j ds]

/-! ## On a closed term, `subst` is `csubst` -/

mutual
theorem subst_closed {v : LBTerm} (hv : closedn 0 v = true) : ∀ (t : LBTerm) (j : Nat),
    subst v j t = csubst v j t
  | .box, _ => rfl
  | .bvar m, j => by
    simp only [subst, csubst]
    by_cases h : m = j
    · subst h; simp [lbLift_closedn _ v 0 hv]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | .fvar _, _ => rfl
  | .lambda _ b, j => by simp only [subst, csubst, subst_closed hv b (j + 1)]
  | .letIn _ b b', j => by
    simp only [subst, csubst, subst_closed hv b j, subst_closed hv b' (j + 1)]
  | .app f a, j => by simp only [subst, csubst, subst_closed hv f j, subst_closed hv a j]
  | .const _, _ => rfl
  | .construct _ _ as, j => by simp only [subst, csubst, substL_closed hv as j]
  | .case _ c bs, j => by simp only [subst, csubst, subst_closed hv c j, substB_closed hv bs j]
  | .proj _ c, j => by simp only [subst, csubst, subst_closed hv c j]
  | .fix ds _, j => by simp only [subst, csubst, substD_closed hv ds (j + ds.length)]
  | .prim _, _ => rfl
theorem substL_closed {v : LBTerm} (hv : closedn 0 v = true) : ∀ (as : List LBTerm) (j : Nat),
    substL v j as = csubstL v j as
  | [], _ => rfl
  | a :: as, j => by simp only [substL, csubstL, subst_closed hv a j, substL_closed hv as j]
theorem substB_closed {v : LBTerm} (hv : closedn 0 v = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), substB v j bs = csubstB v j bs
  | [], _ => rfl
  | (ns, b) :: bs, j => by
    simp only [substB, csubstB, subst_closed hv b (j + ns.length), substB_closed hv bs j]
theorem substD_closed {v : LBTerm} (hv : closedn 0 v = true) :
    ∀ (ds : List (@FixDef LBTerm)) (j : Nat), substD v j ds = csubstD v j ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, j => by simp only [substD, csubstD, subst_closed hv b j, substD_closed hv ds j]
end

/-! ## Below the closedness bound, `subst` is the identity -/

mutual
theorem subst_closedn (v : LBTerm) : ∀ (t : LBTerm) (k j : Nat), closedn k t = true → k ≤ j →
    subst v j t = t
  | .box, _, _, _, _ => rfl
  | .bvar m, k, j, h, hkj => by
    simp only [closedn, decide_eq_true_eq] at h
    simp only [subst]
    rw [if_neg (by omega), if_neg (by omega)]
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, k, j, h, hkj => by
    simp only [closedn] at h
    simp only [subst, subst_closedn v b (k + 1) (j + 1) h (by omega)]
  | .letIn _ b b', k, j, h, hkj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, subst_closedn v b k j h.1 hkj, subst_closedn v b' (k + 1) (j + 1) h.2 (by omega)]
  | .app f a, k, j, h, hkj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, subst_closedn v f k j h.1 hkj, subst_closedn v a k j h.2 hkj]
  | .const _, _, _, _, _ => rfl
  | .construct _ _ as, k, j, h, hkj => by
    simp only [closedn] at h
    simp only [subst, substL_closedn v as k j h hkj]
  | .case _ c bs, k, j, h, hkj => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, subst_closedn v c k j h.1 hkj, substB_closedn v bs k j h.2 hkj]
  | .proj _ c, k, j, h, hkj => by
    simp only [closedn] at h
    simp only [subst, subst_closedn v c k j h hkj]
  | .fix ds _, k, j, h, hkj => by
    simp only [closedn] at h
    simp only [subst, substD_closedn v ds (k + ds.length) (j + ds.length) h (by omega)]
  | .prim _, _, _, _, _ => rfl
theorem substL_closedn (v : LBTerm) : ∀ (as : List LBTerm) (k j : Nat), closednL k as = true →
    k ≤ j → substL v j as = as
  | [], _, _, _, _ => rfl
  | a :: as, k, j, h, hkj => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [substL, subst_closedn v a k j h.1 hkj, substL_closedn v as k j h.2 hkj]
theorem substB_closedn (v : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k j : Nat),
    closednB k bs = true → k ≤ j → substB v j bs = bs
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, k, j, h, hkj => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [substB, subst_closedn v b (k + ns.length) (j + ns.length) h.1 (by omega),
      substB_closedn v bs k j h.2 hkj]
theorem substD_closedn (v : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k j : Nat),
    closednD k ds = true → k ≤ j → substD v j ds = ds
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, j, h, hkj => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [substD, subst_closedn v b k j h.1 hkj, substD_closedn v ds k j h.2 hkj]
end

/-! ## `csubst` over a lift -/

mutual
/-- A closed substitution above a lift. -/
theorem csubst_lbLift {a : LBTerm} (ha : closedn 0 a = true) (l : Nat) : ∀ (t : LBTerm) (i n : Nat),
    i + l ≤ n → csubst a n (lbLift l i t) = lbLift l i (csubst a (n - l) t)
  | .box, _, _, _ => rfl
  | .bvar x, i, n, h => by
    have hl : lbLift l i a = a := lbLift_closedn l a i (closedn_mono a 0 i ha (Nat.zero_le _))
    by_cases hx : i ≤ x
    · have e1 : lbLift l i (.bvar x) = .bvar (x + l) := by simp [lbLift, hx]
      rw [e1]
      by_cases e : x + l = n
      · have e2 : csubst a n (.bvar (x + l)) = a := by simp [csubst, e]
        have e3 : csubst a (n - l) (.bvar x) = a := by simp [csubst, show n - l = x by omega]
        rw [e2, e3, hl]
      · by_cases lt : n < x + l
        · have e2 : csubst a n (.bvar (x + l)) = .bvar (x + l - 1) := by
            simp [csubst, show n ≠ x + l by omega, lt]
          have e3 : csubst a (n - l) (.bvar x) = .bvar (x - 1) := by
            simp [csubst, show n - l ≠ x by omega, show n - l < x by omega]
          rw [e2, e3]
          simp only [lbLift, show i ≤ x - 1 by omega, if_true, LBTerm.bvar.injEq]
          omega
        · have e2 : csubst a n (.bvar (x + l)) = .bvar (x + l) := by
            simp [csubst, show n ≠ x + l by omega, lt]
          have e3 : csubst a (n - l) (.bvar x) = .bvar x := by
            simp [csubst, show n - l ≠ x by omega, show ¬ n - l < x by omega]
          rw [e2, e3, e1]
    · have e1 : lbLift l i (.bvar x) = .bvar x := by simp [lbLift, hx]
      rw [e1]
      have e2 : csubst a n (.bvar x) = .bvar x := by
        simp [csubst, show n ≠ x by omega, show ¬ n < x by omega]
      have e3 : csubst a (n - l) (.bvar x) = .bvar x := by
        simp [csubst, show n - l ≠ x by omega, show ¬ n - l < x by omega]
      rw [e2, e3, e1]
  | .fvar _, _, _, _ => rfl
  | .lambda _ b, i, n, h => by
    simp only [lbLift, csubst, csubst_lbLift ha l b (i + 1) (n + 1) (by omega),
      show n + 1 - l = n - l + 1 by omega]
  | .letIn _ b b', i, n, h => by
    simp only [lbLift, csubst, csubst_lbLift ha l b i n h,
      csubst_lbLift ha l b' (i + 1) (n + 1) (by omega), show n + 1 - l = n - l + 1 by omega]
  | .app f g, i, n, h => by
    simp only [lbLift, csubst, csubst_lbLift ha l f i n h, csubst_lbLift ha l g i n h]
  | .const _, _, _, _ => rfl
  | .construct _ _ as, i, n, h => by
    simp only [lbLift, csubst, csubstL_lbLift ha l as i n h]
  | .case _ c bs, i, n, h => by
    simp only [lbLift, csubst, csubst_lbLift ha l c i n h, csubstB_lbLift ha l bs i n h]
  | .proj _ c, i, n, h => by simp only [lbLift, csubst, csubst_lbLift ha l c i n h]
  | .fix ds _, i, n, h => by
    simp only [lbLift, csubst, length_lbLiftD, length_csubstD,
      csubstD_lbLift ha l ds (i + ds.length) (n + ds.length) (by omega),
      show n + ds.length - l = n - l + ds.length by omega]
  | .prim _, _, _, _ => rfl
theorem csubstL_lbLift {a : LBTerm} (ha : closedn 0 a = true) (l : Nat) :
    ∀ (as : List LBTerm) (i n : Nat), i + l ≤ n →
      csubstL a n (lbLiftL l i as) = lbLiftL l i (csubstL a (n - l) as)
  | [], _, _, _ => rfl
  | t :: as, i, n, h => by
    simp only [lbLiftL, csubstL, csubst_lbLift ha l t i n h, csubstL_lbLift ha l as i n h]
theorem csubstB_lbLift {a : LBTerm} (ha : closedn 0 a = true) (l : Nat) :
    ∀ (bs : List (List BinderName × LBTerm)) (i n : Nat), i + l ≤ n →
      csubstB a n (lbLiftB l i bs) = lbLiftB l i (csubstB a (n - l) bs)
  | [], _, _, _ => rfl
  | (ns, b) :: bs, i, n, h => by
    simp only [lbLiftB, csubstB, csubst_lbLift ha l b (i + ns.length) (n + ns.length) (by omega),
      csubstB_lbLift ha l bs i n h, show n + ns.length - l = n - l + ns.length by omega]
theorem csubstD_lbLift {a : LBTerm} (ha : closedn 0 a = true) (l : Nat) :
    ∀ (ds : List (@FixDef LBTerm)) (i n : Nat), i + l ≤ n →
      csubstD a n (lbLiftD l i ds) = lbLiftD l i (csubstD a (n - l) ds)
  | [], _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, i, n, h => by
    simp only [lbLiftD, csubstD, csubst_lbLift ha l b i n h, csubstD_lbLift ha l ds i n h]
end

/-! ## `csubst` and `subst` commute -/

theorem csubst_bvar_self (a : LBTerm) (n : Nat) : csubst a n (.bvar n) = a := by simp [csubst]
theorem csubst_bvar_gt (a : LBTerm) {n m : Nat} (h : n < m) : csubst a n (.bvar m) = .bvar (m - 1) := by
  simp [csubst, show n ≠ m by omega, h]
theorem csubst_bvar_lt (a : LBTerm) {n m : Nat} (h : m < n) : csubst a n (.bvar m) = .bvar m := by
  simp [csubst, show n ≠ m by omega, show ¬ n < m by omega]
theorem subst_bvar_self (v : LBTerm) (j : Nat) : subst v j (.bvar j) = lbLift j 0 v := by simp [subst]
theorem subst_bvar_gt (v : LBTerm) {j m : Nat} (h : j < m) : subst v j (.bvar m) = .bvar (m - 1) := by
  simp [subst, show m ≠ j by omega, h]
theorem subst_bvar_lt (v : LBTerm) {j m : Nat} (h : m < j) : subst v j (.bvar m) = .bvar m := by
  simp [subst, show m ≠ j by omega, show ¬ j < m by omega]

mutual
/-- **A closed substitution commutes with `subst`.** -/
theorem csubst_subst {a : LBTerm} (ha : closedn 0 a = true) (v : LBTerm) :
    ∀ (t : LBTerm) (j n : Nat), j ≤ n →
      csubst a n (subst v j t) = subst (csubst a (n - j) v) j (csubst a (n + 1) t)
  | .box, _, _, _ => rfl
  | .bvar m, j, n, h => by
    rcases Nat.lt_trichotomy m j with hm | rfl | hm
    · rw [subst_bvar_lt v hm, csubst_bvar_lt a (by omega), csubst_bvar_lt a (by omega),
        subst_bvar_lt _ hm]
    · rw [subst_bvar_self, csubst_bvar_lt a (by omega), subst_bvar_self,
        csubst_lbLift ha m v 0 n (by omega)]
    · rw [subst_bvar_gt v hm]
      rcases Nat.lt_trichotomy m (n + 1) with h2 | rfl | h2
      · rw [csubst_bvar_lt a (by omega), csubst_bvar_lt a h2, subst_bvar_gt _ hm]
      · rw [show n + 1 - 1 = n by omega, csubst_bvar_self, csubst_bvar_self,
          subst_closedn _ a 0 j ha (Nat.zero_le _)]
      · rw [csubst_bvar_gt a (by omega), csubst_bvar_gt a h2, subst_bvar_gt _ (by omega)]
  | .fvar _, _, _, _ => rfl
  | .lambda _ b, j, n, h => by
    simp only [subst, csubst, csubst_subst ha v b (j + 1) (n + 1) (by omega),
      show n + 1 - (j + 1) = n - j by omega]
  | .letIn _ b b', j, n, h => by
    simp only [subst, csubst, csubst_subst ha v b j n h,
      csubst_subst ha v b' (j + 1) (n + 1) (by omega), show n + 1 - (j + 1) = n - j by omega]
  | .app f g, j, n, h => by
    simp only [subst, csubst, csubst_subst ha v f j n h, csubst_subst ha v g j n h]
  | .const _, _, _, _ => rfl
  | .construct _ _ as, j, n, h => by simp only [subst, csubst, csubstL_substL ha v as j n h]
  | .case _ c bs, j, n, h => by
    simp only [subst, csubst, csubst_subst ha v c j n h, csubstB_substB ha v bs j n h]
  | .proj _ c, j, n, h => by simp only [subst, csubst, csubst_subst ha v c j n h]
  | .fix ds _, j, n, h => by
    simp only [subst, csubst, length_substD, length_csubstD,
      csubstD_substD ha v ds (j + ds.length) (n + ds.length) (by omega),
      show n + ds.length - (j + ds.length) = n - j by omega,
      show n + 1 + ds.length = n + ds.length + 1 by omega]
  | .prim _, _, _, _ => rfl
theorem csubstL_substL {a : LBTerm} (ha : closedn 0 a = true) (v : LBTerm) :
    ∀ (as : List LBTerm) (j n : Nat), j ≤ n →
      csubstL a n (substL v j as) = substL (csubst a (n - j) v) j (csubstL a (n + 1) as)
  | [], _, _, _ => rfl
  | t :: as, j, n, h => by
    simp only [substL, csubstL, csubst_subst ha v t j n h, csubstL_substL ha v as j n h]
theorem csubstB_substB {a : LBTerm} (ha : closedn 0 a = true) (v : LBTerm) :
    ∀ (bs : List (List BinderName × LBTerm)) (j n : Nat), j ≤ n →
      csubstB a n (substB v j bs) = substB (csubst a (n - j) v) j (csubstB a (n + 1) bs)
  | [], _, _, _ => rfl
  | (ns, b) :: bs, j, n, h => by
    simp only [substB, csubstB, csubst_subst ha v b (j + ns.length) (n + ns.length) (by omega),
      csubstB_substB ha v bs j n h, show n + ns.length - (j + ns.length) = n - j by omega,
      show n + 1 + ns.length = n + ns.length + 1 by omega]
theorem csubstD_substD {a : LBTerm} (ha : closedn 0 a = true) (v : LBTerm) :
    ∀ (ds : List (@FixDef LBTerm)) (j n : Nat), j ≤ n →
      csubstD a n (substD v j ds) = substD (csubst a (n - j) v) j (csubstD a (n + 1) ds)
  | [], _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, n, h => by
    simp only [substD, csubstD, csubst_subst ha v b j n h, csubstD_substD ha v ds j n h]
end

/-! ## Closedness -/

mutual
theorem closedn_subst {v : LBTerm} : ∀ (t : LBTerm) (j k : Nat), closedn (k + 1) t = true → j ≤ k →
    closedn (k - j) v = true → closedn k (subst v j t) = true
  | .box, _, _, _, _, _ => rfl
  | .bvar m, j, k, h, hj, hv => by
    simp only [closedn, decide_eq_true_eq] at h
    rcases Nat.lt_trichotomy m j with hm | rfl | hm
    · rw [subst_bvar_lt v hm]; simp only [closedn, decide_eq_true_eq]; omega
    · rw [subst_bvar_self]
      have := closedn_lbLift m v (k - m) 0 hv (Nat.zero_le _)
      rwa [show k - m + m = k by omega] at this
    · rw [subst_bvar_gt v hm]; simp only [closedn, decide_eq_true_eq]; omega
  | .fvar _, _, _, _, _, _ => rfl
  | .lambda _ b, j, k, h, hj, hv => by
    simp only [closedn] at h; simp only [subst, closedn]
    exact closedn_subst b (j + 1) (k + 1) h (by omega) (by rwa [show k + 1 - (j + 1) = k - j by omega])
  | .letIn _ b b', j, k, h, hj, hv => by
    simp only [closedn, Bool.and_eq_true] at h; simp only [subst, closedn, Bool.and_eq_true]
    exact ⟨closedn_subst b j k h.1 hj hv, closedn_subst b' (j + 1) (k + 1) h.2 (by omega)
      (by rwa [show k + 1 - (j + 1) = k - j by omega])⟩
  | .app f g, j, k, h, hj, hv => by
    simp only [closedn, Bool.and_eq_true] at h; simp only [subst, closedn, Bool.and_eq_true]
    exact ⟨closedn_subst f j k h.1 hj hv, closedn_subst g j k h.2 hj hv⟩
  | .const _, _, _, _, _, _ => rfl
  | .construct _ _ as, j, k, h, hj, hv => by
    simp only [closedn] at h; simp only [subst, closedn]
    exact closednL_substL as j k h hj hv
  | .case _ c bs, j, k, h, hj, hv => by
    simp only [closedn, Bool.and_eq_true] at h; simp only [subst, closedn, Bool.and_eq_true]
    exact ⟨closedn_subst c j k h.1 hj hv, closednB_substB bs j k h.2 hj hv⟩
  | .proj _ c, j, k, h, hj, hv => by
    simp only [closedn] at h; simp only [subst, closedn]
    exact closedn_subst c j k h hj hv
  | .fix ds _, j, k, h, hj, hv => by
    simp only [closedn] at h; simp only [subst, closedn]
    rw [length_substD]
    exact closednD_substD ds (j + ds.length) (k + ds.length)
      (by rwa [show k + ds.length + 1 = k + 1 + ds.length by omega]) (by omega)
      (by rwa [show k + ds.length - (j + ds.length) = k - j by omega])
  | .prim _, _, _, _, _, _ => rfl
theorem closednL_substL {v : LBTerm} : ∀ (as : List LBTerm) (j k : Nat), closednL (k + 1) as = true →
    j ≤ k → closedn (k - j) v = true → closednL k (substL v j as) = true
  | [], _, _, _, _, _ => rfl
  | t :: as, j, k, h, hj, hv => by
    simp only [closednL, Bool.and_eq_true] at h; simp only [substL, closednL, Bool.and_eq_true]
    exact ⟨closedn_subst t j k h.1 hj hv, closednL_substL as j k h.2 hj hv⟩
theorem closednB_substB {v : LBTerm} : ∀ (bs : List (List BinderName × LBTerm)) (j k : Nat),
    closednB (k + 1) bs = true → j ≤ k → closedn (k - j) v = true →
    closednB k (substB v j bs) = true
  | [], _, _, _, _, _ => rfl
  | (ns, b) :: bs, j, k, h, hj, hv => by
    simp only [closednB, Bool.and_eq_true] at h; simp only [substB, closednB, Bool.and_eq_true]
    exact ⟨closedn_subst b (j + ns.length) (k + ns.length)
        (by rw [show k + ns.length + 1 = k + 1 + ns.length by omega]; exact h.1) (by omega)
        (by rwa [show k + ns.length - (j + ns.length) = k - j by omega]),
      closednB_substB bs j k h.2 hj hv⟩
theorem closednD_substD {v : LBTerm} : ∀ (ds : List (@FixDef LBTerm)) (j k : Nat),
    closednD (k + 1) ds = true → j ≤ k → closedn (k - j) v = true →
    closednD k (substD v j ds) = true
  | [], _, _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, k, h, hj, hv => by
    simp only [closednD, Bool.and_eq_true] at h; simp only [substD, closednD, Bool.and_eq_true]
    exact ⟨closedn_subst b j k h.1 hj hv, closednD_substD ds j k h.2 hj hv⟩
end

end Middle
