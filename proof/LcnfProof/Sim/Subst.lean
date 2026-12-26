import EraseProof.TargetFacts

/-!
# Equality of free variables

The Boolean equality of Lean's free variables (`FVarId`) decides their equality (`fvarId_beq_iff`).
This gives the instances `DecidableEq FVarId` and `LawfulBEq FVarId`.
-/

open Lean EraseProof

namespace LcnfProof.Sim

/-- Copied from `EraseProof/Bridge/Basic.lean`. -/
theorem fvarId_beq_iff (x y : FVarId) : (x == y) = true ↔ x = y := by
  cases x; cases y
  show instBEqFVarId.beq _ _ = true ↔ _
  simp [instBEqFVarId.beq]

instance : DecidableEq FVarId := fun a b => decidable_of_iff _ (fvarId_beq_iff a b)

instance : LawfulBEq FVarId where
  eq_of_beq h := (fvarId_beq_iff _ _).1 h
  rfl := (fvarId_beq_iff _ _).2 rfl

mutual
/-- Copied from `EraseProof/TargetLift.lean` (`closed_upwards`). -/
theorem closedn_mono : ∀ (t : LBTerm) (k k' : Nat), closedn k t = true → k ≤ k' →
    closedn k' t = true
  | .box, _, _, _, _ => rfl
  | .bvar m, k, k', h, hk => by simp only [closedn, decide_eq_true_eq] at h ⊢; omega
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, k, k', h, hk => closedn_mono b (k + 1) (k' + 1) h (by omega)
  | .letIn _ b b', k, k', h, hk => by
    simp only [closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono b k k' h.1 hk, closedn_mono b' (k + 1) (k' + 1) h.2 (by omega)⟩
  | .app u v, k, k', h, hk => by
    simp only [closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono u k k' h.1 hk, closedn_mono v k k' h.2 hk⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ args, k, k', h, hk => closednL_mono args k k' h hk
  | .case _ c brs, k, k', h, hk => by
    simp only [closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono c k k' h.1 hk, closednB_mono brs k k' h.2 hk⟩
  | .proj _ c, k, k', h, hk => closedn_mono c k k' h hk
  | .fix defs _, k, k', h, hk => closednD_mono defs _ _ h (by omega)
  | .prim _, _, _, _, _ => rfl
theorem closednL_mono : ∀ (as : List LBTerm) (k k' : Nat), closednL k as = true → k ≤ k' →
    closednL k' as = true
  | [], _, _, _, _ => rfl
  | a :: as, k, k', h, hk => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono a k k' h.1 hk, closednL_mono as k k' h.2 hk⟩
theorem closednB_mono : ∀ (bs : List (List BinderName × LBTerm)) (k k' : Nat),
    closednB k bs = true → k ≤ k' → closednB k' bs = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, k, k', h, hk => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono b _ _ h.1 (by omega), closednB_mono bs k k' h.2 hk⟩
theorem closednD_mono : ∀ (ds : List (@FixDef LBTerm)) (k k' : Nat), closednD k ds = true →
    k ≤ k' → closednD k' ds = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, k', h, hk => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_mono b k k' h.1 hk, closednD_mono ds k k' h.2 hk⟩
end

mutual
/-- Abstracting a free variable that does not occur is the identity. Copied from
`EraseProof/TargetLift.lean`. -/
theorem toBvar_noFVar (x : FVarId) : ∀ (t : LBTerm) (d : Nat), hasFVar x t = false →
    toBvar x d t = t
  | .box, _, _ => rfl
  | .bvar _, _, _ => rfl
  | .fvar y, d, h => by
    simp only [hasFVar] at h
    simp only [toBvar]
    rw [ite_eq_right]
    intro hy
    have := (fvarId_beq_iff y x).mp hy
    subst this
    rw [(fvarId_beq_iff y y).mpr rfl] at h
    cases h
  | .lambda na b, d, h => by simp only [toBvar, toBvar_noFVar x b (d + 1) h]
  | .letIn na b b', d, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [toBvar, toBvar_noFVar x b d h.1, toBvar_noFVar x b' (d + 1) h.2]
  | .app u v, d, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [toBvar, toBvar_noFVar x u d h.1, toBvar_noFVar x v d h.2]
  | .const _, _, _ => rfl
  | .construct i c args, d, h => by simp only [toBvar, toBvarL_noFVar x args d h]
  | .case (_, _) c brs, d, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at h
    simp only [toBvar, toBvar_noFVar x c d h.1, toBvarB_noFVar x brs d h.2]
  | .proj p c, d, h => by simp only [toBvar, toBvar_noFVar x c d h]
  | .fix defs i, d, h => by simp only [toBvar, toBvarD_noFVar x defs _ h]
  | .prim _, _, _ => rfl
theorem toBvarL_noFVar (x : FVarId) : ∀ (as : List LBTerm) (d : Nat), hasFVarL x as = false →
    toBvarList x d as = as
  | [], _, _ => rfl
  | a :: as, d, h => by
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    simp only [toBvarList, toBvar_noFVar x a d h.1, toBvarL_noFVar x as d h.2]
theorem toBvarB_noFVar (x : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (d : Nat),
    hasFVarB x bs = false → toBvarAlts x d bs = bs
  | [], _, _ => rfl
  | (ns, b) :: bs, d, h => by
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    simp only [toBvarAlts, toBvar_noFVar x b _ h.1, toBvarB_noFVar x bs d h.2]
theorem toBvarD_noFVar (x : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (d : Nat),
    hasFVarD x ds = false → toBvarDefs x d ds = ds
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, d, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    simp only [toBvarDefs, toBvar_noFVar x b d h.1, toBvarD_noFVar x ds d h.2]
end

/-! ## Substitution -/

mutual
/-- Replace every free variable `y` by `f y`. The terms `f y` are meant to be closed, so no
lifting is needed under binders. -/
def subst (f : FVarId → LBTerm) : LBTerm → LBTerm
  | .box => .box
  | .bvar i => .bvar i
  | .fvar y => f y
  | .lambda na b => .lambda na (subst f b)
  | .letIn na b b' => .letIn na (subst f b) (subst f b')
  | .app u v => .app (subst f u) (subst f v)
  | .const kn => .const kn
  | .construct i c args => .construct i c (substL f args)
  | .case ip c brs => .case ip (subst f c) (substB f brs)
  | .proj p c => .proj p (subst f c)
  | .fix defs i => .fix (substD f defs) i
  | .prim p => .prim p
def substL (f : FVarId → LBTerm) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => subst f a :: substL f as
def substB (f : FVarId → LBTerm) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, subst f b) :: substB f bs
def substD (f : FVarId → LBTerm) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, subst f b, r⟩ :: substD f ds
end

theorem length_substD (f : FVarId → LBTerm) : ∀ ds : List (@FixDef LBTerm),
    (substD f ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [substD, length_substD f ds]

/-- The term has no free variable. -/
def NoFV (t : LBTerm) : Prop := ∀ y, hasFVar y t = false

mutual
theorem subst_noFVar (f : FVarId → LBTerm) : ∀ (t : LBTerm), (∀ y, hasFVar y t = false) →
    subst f t = t
  | .box, _ => rfl
  | .bvar _, _ => rfl
  | .fvar y, h => by have := h y; simp [hasFVar] at this
  | .lambda na b, h => by simp only [subst, subst_noFVar f b (fun y => by simpa [hasFVar] using h y)]
  | .letIn na b b', h => by
    have h1 : ∀ y, hasFVar y b = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVar y b' = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.2
    simp only [subst, subst_noFVar f b h1, subst_noFVar f b' h2]
  | .app u v, h => by
    have h1 : ∀ y, hasFVar y u = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVar y v = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.2
    simp only [subst, subst_noFVar f u h1, subst_noFVar f v h2]
  | .const _, _ => rfl
  | .construct i c args, h => by
    simp only [subst, substL_noFVar f args (fun y => by simpa [hasFVar] using h y)]
  | .case ip c brs, h => by
    have h1 : ∀ y, hasFVar y c = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVarB y brs = false := fun y => by
      have := h y; simp only [hasFVar, Bool.or_eq_false_iff] at this; exact this.2
    simp only [subst, subst_noFVar f c h1, substB_noFVar f brs h2]
  | .proj p c, h => by simp only [subst, subst_noFVar f c (fun y => by simpa [hasFVar] using h y)]
  | .fix defs i, h => by
    simp only [subst, substD_noFVar f defs (fun y => by simpa [hasFVar] using h y)]
  | .prim _, _ => rfl
theorem substL_noFVar (f : FVarId → LBTerm) : ∀ (as : List LBTerm), (∀ y, hasFVarL y as = false) →
    substL f as = as
  | [], _ => rfl
  | a :: as, h => by
    have h1 : ∀ y, hasFVar y a = false := fun y => by
      have := h y; simp only [hasFVarL, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVarL y as = false := fun y => by
      have := h y; simp only [hasFVarL, Bool.or_eq_false_iff] at this; exact this.2
    simp only [substL, subst_noFVar f a h1, substL_noFVar f as h2]
theorem substB_noFVar (f : FVarId → LBTerm) : ∀ (bs : List (List BinderName × LBTerm)),
    (∀ y, hasFVarB y bs = false) → substB f bs = bs
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    have h1 : ∀ y, hasFVar y b = false := fun y => by
      have := h y; simp only [hasFVarB, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVarB y bs = false := fun y => by
      have := h y; simp only [hasFVarB, Bool.or_eq_false_iff] at this; exact this.2
    simp only [substB, subst_noFVar f b h1, substB_noFVar f bs h2]
theorem substD_noFVar (f : FVarId → LBTerm) : ∀ (ds : List (@FixDef LBTerm)),
    (∀ y, hasFVarD y ds = false) → substD f ds = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, h => by
    have h1 : ∀ y, hasFVar y b = false := fun y => by
      have := h y; simp only [hasFVarD, Bool.or_eq_false_iff] at this; exact this.1
    have h2 : ∀ y, hasFVarD y ds = false := fun y => by
      have := h y; simp only [hasFVarD, Bool.or_eq_false_iff] at this; exact this.2
    simp only [substD, subst_noFVar f b h1, substD_noFVar f ds h2]
end

mutual
theorem hasFVar_subst (f : FVarId → LBTerm) (y : FVarId) (hf : ∀ z, hasFVar y (f z) = false) :
    ∀ (t : LBTerm), hasFVar y (subst f t) = false
  | .box => rfl
  | .bvar _ => rfl
  | .fvar z => hf z
  | .lambda _ b => hasFVar_subst f y hf b
  | .letIn _ b b' => by
    simp only [subst, hasFVar, hasFVar_subst f y hf b, hasFVar_subst f y hf b', Bool.or_self]
  | .app u v => by
    simp only [subst, hasFVar, hasFVar_subst f y hf u, hasFVar_subst f y hf v, Bool.or_self]
  | .const _ => rfl
  | .construct _ _ args => hasFVarL_subst f y hf args
  | .case _ c brs => by
    simp only [subst, hasFVar, hasFVar_subst f y hf c, hasFVarB_subst f y hf brs, Bool.or_self]
  | .proj _ c => hasFVar_subst f y hf c
  | .fix defs _ => hasFVarD_subst f y hf defs
  | .prim _ => rfl
theorem hasFVarL_subst (f : FVarId → LBTerm) (y : FVarId) (hf : ∀ z, hasFVar y (f z) = false) :
    ∀ (as : List LBTerm), hasFVarL y (substL f as) = false
  | [] => rfl
  | a :: as => by
    simp only [substL, hasFVarL, hasFVar_subst f y hf a, hasFVarL_subst f y hf as, Bool.or_self]
theorem hasFVarB_subst (f : FVarId → LBTerm) (y : FVarId) (hf : ∀ z, hasFVar y (f z) = false) :
    ∀ (bs : List (List BinderName × LBTerm)), hasFVarB y (substB f bs) = false
  | [] => rfl
  | (_, b) :: bs => by
    simp only [substB, hasFVarB, hasFVar_subst f y hf b, hasFVarB_subst f y hf bs, Bool.or_self]
theorem hasFVarD_subst (f : FVarId → LBTerm) (y : FVarId) (hf : ∀ z, hasFVar y (f z) = false) :
    ∀ (ds : List (@FixDef LBTerm)), hasFVarD y (substD f ds) = false
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by
    simp only [substD, hasFVarD, hasFVar_subst f y hf b, hasFVarD_subst f y hf ds, Bool.or_self]
end

mutual
theorem closedn_subst (f : FVarId → LBTerm) (hf : ∀ z, closedn 0 (f z) = true) :
    ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (subst f t) = true
  | .box, _, _ => rfl
  | .bvar _, _, h => h
  | .fvar z, k, _ => closedn_mono _ 0 k (hf z) (Nat.zero_le _)
  | .lambda _ b, k, h => closedn_subst f hf b (k + 1) h
  | .letIn _ b b', k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, closedn, closedn_subst f hf b k h.1, closedn_subst f hf b' (k + 1) h.2,
      Bool.and_self]
  | .app u v, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, closedn, closedn_subst f hf u k h.1, closedn_subst f hf v k h.2,
      Bool.and_self]
  | .const _, _, _ => rfl
  | .construct _ _ args, k, h => closednL_subst f hf args k h
  | .case _ c brs, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [subst, closedn, closedn_subst f hf c k h.1, closednB_subst f hf brs k h.2,
      Bool.and_self]
  | .proj _ c, k, h => closedn_subst f hf c k h
  | .fix defs _, k, h => by
    simp only [closedn] at h
    simp only [subst, closedn, length_substD]
    exact closednD_subst f hf defs _ h
  | .prim _, _, _ => rfl
theorem closednL_subst (f : FVarId → LBTerm) (hf : ∀ z, closedn 0 (f z) = true) :
    ∀ (as : List LBTerm) (k : Nat), closednL k as = true → closednL k (substL f as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [substL, closednL, closedn_subst f hf a k h.1, closednL_subst f hf as k h.2,
      Bool.and_self]
theorem closednB_subst (f : FVarId → LBTerm) (hf : ∀ z, closedn 0 (f z) = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
      closednB k (substB f bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [substB, closednB, closedn_subst f hf b _ h.1, closednB_subst f hf bs k h.2,
      Bool.and_self]
theorem closednD_subst (f : FVarId → LBTerm) (hf : ∀ z, closedn 0 (f z) = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
      closednD k (substD f ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [substD, closednD, closedn_subst f hf b k h.1, closednD_subst f hf ds k h.2,
      Bool.and_self]
end

mutual
theorem subst_subst (f g : FVarId → LBTerm) :
    ∀ (t : LBTerm), subst g (subst f t) = subst (fun z => subst g (f z)) t
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .lambda _ b => by simp only [subst, subst_subst f g b]
  | .letIn _ b b' => by simp only [subst, subst_subst f g b, subst_subst f g b']
  | .app u v => by simp only [subst, subst_subst f g u, subst_subst f g v]
  | .const _ => rfl
  | .construct _ _ args => by simp only [subst, substL_subst f g args]
  | .case _ c brs => by simp only [subst, subst_subst f g c, substB_subst f g brs]
  | .proj _ c => by simp only [subst, subst_subst f g c]
  | .fix defs _ => by simp only [subst, substD_subst f g defs]
  | .prim _ => rfl
theorem substL_subst (f g : FVarId → LBTerm) :
    ∀ (as : List LBTerm), substL g (substL f as) = substL (fun z => subst g (f z)) as
  | [] => rfl
  | a :: as => by simp only [substL, subst_subst f g a, substL_subst f g as]
theorem substB_subst (f g : FVarId → LBTerm) : ∀ (bs : List (List BinderName × LBTerm)),
    substB g (substB f bs) = substB (fun z => subst g (f z)) bs
  | [] => rfl
  | (_, b) :: bs => by simp only [substB, subst_subst f g b, substB_subst f g bs]
theorem substD_subst (f g : FVarId → LBTerm) : ∀ (ds : List (@FixDef LBTerm)),
    substD g (substD f ds) = substD (fun z => subst g (f z)) ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [substD, subst_subst f g b, substD_subst f g ds]
end

/-- `f` with `x` mapped to `u`. -/
def upd (f : FVarId → LBTerm) (x : FVarId) (u : LBTerm) : FVarId → LBTerm :=
  fun z => if x == z then u else f z

mutual
/-- `subst` commutes with abstracting `x` when the substitution keeps `x` and no other image
contains `x`. -/
theorem subst_toBvar (f : FVarId → LBTerm) (x : FVarId)
    (hf : ∀ z, z ≠ x → hasFVar x (f z) = false) :
    ∀ (t : LBTerm) (k : Nat), subst f (toBvar x k t) = toBvar x k (subst (upd f x (.fvar x)) t)
  | .box, _ => rfl
  | .bvar _, _ => rfl
  | .fvar y, k => by
    by_cases hy : y = x
    · subst hy; simp [toBvar, subst, upd]
    · have h1 : (y == x) = false := beq_false_of_ne hy
      have h2 : (x == y) = false := beq_false_of_ne (Ne.symm hy)
      simp only [toBvar, subst, upd, h1, h2, Bool.false_eq_true, ite_false]
      exact (toBvar_noFVar x _ k (hf y hy)).symm
  | .lambda _ b, k => by simp only [toBvar, subst, subst_toBvar f x hf b (k + 1)]
  | .letIn _ b b', k => by
    simp only [toBvar, subst, subst_toBvar f x hf b k, subst_toBvar f x hf b' (k + 1)]
  | .app u v, k => by simp only [toBvar, subst, subst_toBvar f x hf u k, subst_toBvar f x hf v k]
  | .const _, _ => rfl
  | .construct _ _ args, k => by simp only [toBvar, subst, substL_toBvar f x hf args k]
  | .case (_, _) c brs, k => by
    simp only [toBvar, subst, subst_toBvar f x hf c k, substB_toBvar f x hf brs k]
  | .proj _ c, k => by simp only [toBvar, subst, subst_toBvar f x hf c k]
  | .fix defs _, k => by
    simp only [toBvar, subst, length_substD]
    rw [substD_toBvar f x hf defs]
  | .prim _, _ => rfl
theorem substL_toBvar (f : FVarId → LBTerm) (x : FVarId)
    (hf : ∀ z, z ≠ x → hasFVar x (f z) = false) :
    ∀ (as : List LBTerm) (k : Nat),
      substL f (toBvarList x k as) = toBvarList x k (substL (upd f x (.fvar x)) as)
  | [], _ => rfl
  | a :: as, k => by
    simp only [toBvarList, substL, subst_toBvar f x hf a k, substL_toBvar f x hf as k]
theorem substB_toBvar (f : FVarId → LBTerm) (x : FVarId)
    (hf : ∀ z, z ≠ x → hasFVar x (f z) = false) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
      substB f (toBvarAlts x k bs) = toBvarAlts x k (substB (upd f x (.fvar x)) bs)
  | [], _ => rfl
  | (_, b) :: bs, k => by
    simp only [toBvarAlts, substB, subst_toBvar f x hf b, substB_toBvar f x hf bs k]
theorem substD_toBvar (f : FVarId → LBTerm) (x : FVarId)
    (hf : ∀ z, z ≠ x → hasFVar x (f z) = false) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
      substD f (toBvarDefs x k ds) = toBvarDefs x k (substD (upd f x (.fvar x)) ds)
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by
    simp only [toBvarDefs, substD, subst_toBvar f x hf b k, substD_toBvar f x hf ds k]
end

theorem length_toBvarDefs (x : FVarId) (k : Nat) : ∀ ds : List (@FixDef LBTerm),
    (toBvarDefs x k ds).length = ds.length
  | [] => rfl
  | _ :: ds => by simp [toBvarDefs, length_toBvarDefs x k ds]

mutual
/-- Instantiating an abstracted variable with a closed term is substitution. -/
theorem csubst_toBvar (v : LBTerm) (hv : closedn 0 v = true) (x : FVarId) :
    ∀ (t : LBTerm) (k : Nat), closedn k t = true →
      csubst v k (toBvar x k t) = subst (upd .fvar x v) t
  | .box, _, _ => rfl
  | .bvar i, k, h => by
    simp only [closedn, decide_eq_true_eq] at h
    simp only [toBvar, csubst, subst]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  | .fvar y, k, _ => by
    by_cases hy : y = x
    · subst hy; simp [toBvar, csubst, subst, upd]
    · have h1 : (y == x) = false := beq_false_of_ne hy
      have h2 : (x == y) = false := beq_false_of_ne (Ne.symm hy)
      simp only [toBvar, csubst, subst, upd, h1, h2, Bool.false_eq_true, ite_false]
  | .lambda _ b, k, h => by
    simp only [closedn] at h
    simp only [toBvar, csubst, subst, csubst_toBvar v hv x b (k + 1) h]
  | .letIn _ b b', k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, csubst, subst, csubst_toBvar v hv x b k h.1,
      csubst_toBvar v hv x b' (k + 1) h.2]
  | .app u w, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, csubst, subst, csubst_toBvar v hv x u k h.1, csubst_toBvar v hv x w k h.2]
  | .const _, _, _ => rfl
  | .construct _ _ args, k, h => by
    simp only [closedn] at h
    simp only [toBvar, csubst, subst, csubstL_toBvar v hv x args k h]
  | .case (_, _) c brs, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [toBvar, csubst, subst, csubst_toBvar v hv x c k h.1,
      csubstB_toBvar v hv x brs k h.2]
  | .proj _ c, k, h => by
    simp only [closedn] at h
    simp only [toBvar, csubst, subst, csubst_toBvar v hv x c k h]
  | .fix defs _, k, h => by
    simp only [closedn] at h
    have hl := length_toBvarDefs x (k + defs.length) defs
    simp only [toBvar, csubst, subst, hl, csubstD_toBvar v hv x defs _ h]
  | .prim _, _, _ => rfl
theorem csubstL_toBvar (v : LBTerm) (hv : closedn 0 v = true) (x : FVarId) :
    ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
      csubstL v k (toBvarList x k as) = substL (upd .fvar x v) as
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [toBvarList, csubstL, substL, csubst_toBvar v hv x a k h.1,
      csubstL_toBvar v hv x as k h.2]
theorem csubstB_toBvar (v : LBTerm) (hv : closedn 0 v = true) (x : FVarId) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
      csubstB v k (toBvarAlts x k bs) = substB (upd .fvar x v) bs
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [toBvarAlts, csubstB, substB, csubst_toBvar v hv x b _ h.1,
      csubstB_toBvar v hv x bs k h.2]
theorem csubstD_toBvar (v : LBTerm) (hv : closedn 0 v = true) (x : FVarId) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
      csubstD v k (toBvarDefs x k ds) = substD (upd .fvar x v) ds
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [toBvarDefs, csubstD, substD, csubst_toBvar v hv x b k h.1,
      csubstD_toBvar v hv x ds k h.2]
end

theorem subst_congr {f g : FVarId → LBTerm} (h : ∀ z, f z = g z) (t : LBTerm) :
    subst f t = subst g t := by
  have : f = g := funext h
  subst this; rfl

end LcnfProof.Sim
