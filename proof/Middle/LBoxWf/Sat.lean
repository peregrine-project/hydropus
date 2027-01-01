import Middle.LBoxWf.Basic

/-!
# Saturation without the binder condition

`satT` (pass B's saturation, `LcnfProof/PassBN/Sat.lean`) has two parts: realised axioms applied
to enough arguments, and `limbsOK` at every `λ`. Under `noLimbs` (no binder `limbs`, a conjunct of
`WfLB`) the second part holds (`limbsOK_of_isLimbs`). `satU` is the first part alone; the passes
are shown to preserve `satU`, and `satT` of the output follows from `satU` and `noLimbs` of the
output (`satT_of_satU`). Counterpart: none (pass B's own side condition).
-/

open Lean EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

mutual
/-- `satT` without `limbsOK`. -/
def satU : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone
  | .lambda _ b => satU b
  | .letIn _ b b' => satU b && satU b'
  | .app f a => satSU 1 f && satU a
  | .construct _ _ args => satUL args
  | .case _ d brs => satU d && satUB brs
  | .proj _ d => satU d
  | .fix defs _ => satUD defs
/-- `satS` without `limbsOK`. -/
def satSU : Nat → LBTerm → Bool
  | _, .box | _, .bvar _ | _, .fvar _ | _, .prim _ => true
  | k, .const c => decide (axAr c ≤ k)
  | _, .lambda _ b => satU b
  | _, .letIn _ b b' => satU b && satU b'
  | k, .app f a => satSU (k + 1) f && satU a
  | _, .construct _ _ args => satUL args
  | _, .case _ d brs => satU d && satUB brs
  | _, .proj _ d => satU d
  | _, .fix defs _ => satUD defs
/-- `satU` on lists. -/
def satUL : List LBTerm → Bool
  | [] => true
  | t :: ts => satU t && satUL ts
/-- `satU` on branches. -/
def satUB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => satU b && satUB bs
/-- `satU` on fixpoint bodies. -/
def satUD : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => satU d.body && satUD ds
end

theorem limbsOK_of_isLimbs {na : BinderName} {b : LBTerm} (h : isLimbs na = false) :
    limbsOK na b = true := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [isLimbs, beq_eq_false_iff_ne, ne_eq] at h
    simp [limbsOK, h]

theorem noLimbs_app (f a : LBTerm) : noLimbs (.app f a) = (noLimbs f && noLimbs a) := by
  simp only [noLimbs]

mutual
theorem satU_of_satT : ∀ t : LBTerm, satT t = true → satU t = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const _, h => h
  | .lambda _ b, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact satU_of_satT b h.2
  | .letIn _ b c, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT b h.1, satU_of_satT c h.2⟩
  | .app f a, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satSU_of_satS f _ h.1, satU_of_satT a h.2⟩
  | .construct _ _ as, h => by simp only [satT, satU] at h ⊢; exact satUL_of_satL as h
  | .case _ d bs, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT d h.1, satUB_of_satB bs h.2⟩
  | .proj _ d, h => by simp only [satT, satU] at h ⊢; exact satU_of_satT d h
  | .fix ds _, h => by simp only [satT, satU] at h ⊢; exact satUD_of_satD ds h
theorem satSU_of_satS : ∀ (t : LBTerm) (k : Nat), satS k t = true → satSU k t = true
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .const _, _, h => h
  | .lambda _ b, _, h => by
    simp only [satS, satSU, Bool.and_eq_true] at h ⊢; exact satU_of_satT b h.2
  | .letIn _ b c, _, h => by
    simp only [satS, satSU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT b h.1, satU_of_satT c h.2⟩
  | .app f a, _, h => by
    simp only [satS, satSU, Bool.and_eq_true] at h ⊢; exact ⟨satSU_of_satS f _ h.1, satU_of_satT a h.2⟩
  | .construct _ _ as, _, h => by simp only [satS, satSU] at h ⊢; exact satUL_of_satL as h
  | .case _ d bs, _, h => by
    simp only [satS, satSU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT d h.1, satUB_of_satB bs h.2⟩
  | .proj _ d, _, h => by simp only [satS, satSU] at h ⊢; exact satU_of_satT d h
  | .fix ds _, _, h => by simp only [satS, satSU] at h ⊢; exact satUD_of_satD ds h
theorem satUL_of_satL : ∀ as : List LBTerm, satL as = true → satUL as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satL, satUL, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT a h.1, satUL_of_satL as h.2⟩
theorem satUB_of_satB : ∀ bs : List (List BinderName × LBTerm), satB bs = true → satUB bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satB, satUB, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT b h.1, satUB_of_satB bs h.2⟩
theorem satUD_of_satD : ∀ ds : List (@FixDef LBTerm), satD ds = true → satUD ds = true
  | [], _ => rfl
  | d :: ds, h => by
    simp only [satD, satUD, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT _ h.1, satUD_of_satD ds h.2⟩
end

mutual
theorem satT_of_satU : ∀ t : LBTerm, satU t = true → noLimbs t = true → satT t = true
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .const _, h, _ => h
  | .lambda na b, h, hn => by
    simp only [satT, satU, noLimbs, Bool.and_eq_true, Bool.not_eq_true'] at h hn ⊢
    exact ⟨limbsOK_of_isLimbs hn.1, satT_of_satU b h hn.2⟩
  | .letIn _ b c, h, hn => by
    simp only [satT, satU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU b h.1 hn.1, satT_of_satU c h.2 hn.2⟩
  | .app f a, h, hn => by
    simp only [satT, satU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satS_of_satSU f _ h.1 hn.1, satT_of_satU a h.2 hn.2⟩
  | .construct _ _ as, h, hn => by
    simp only [satT, satU, noLimbs] at h hn ⊢; exact satL_of_satUL as h hn
  | .case _ d bs, h, hn => by
    simp only [satT, satU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU d h.1 hn.1, satB_of_satUB bs h.2 hn.2⟩
  | .proj _ d, h, hn => by simp only [satT, satU, noLimbs] at h hn ⊢; exact satT_of_satU d h hn
  | .fix ds _, h, hn => by simp only [satT, satU, noLimbs] at h hn ⊢; exact satD_of_satUD ds h hn
theorem satS_of_satSU : ∀ (t : LBTerm) (k : Nat), satSU k t = true → noLimbs t = true →
    satS k t = true
  | .box, _, _, _ | .bvar _, _, _, _ | .fvar _, _, _, _ | .prim _, _, _, _ => rfl
  | .const _, _, h, _ => h
  | .lambda na b, _, h, hn => by
    simp only [satS, satSU, noLimbs, Bool.and_eq_true, Bool.not_eq_true'] at h hn ⊢
    exact ⟨limbsOK_of_isLimbs hn.1, satT_of_satU b h hn.2⟩
  | .letIn _ b c, _, h, hn => by
    simp only [satS, satSU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU b h.1 hn.1, satT_of_satU c h.2 hn.2⟩
  | .app f a, _, h, hn => by
    simp only [satS, satSU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satS_of_satSU f _ h.1 hn.1, satT_of_satU a h.2 hn.2⟩
  | .construct _ _ as, _, h, hn => by
    simp only [satS, satSU, noLimbs] at h hn ⊢; exact satL_of_satUL as h hn
  | .case _ d bs, _, h, hn => by
    simp only [satS, satSU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU d h.1 hn.1, satB_of_satUB bs h.2 hn.2⟩
  | .proj _ d, _, h, hn => by simp only [satS, satSU, noLimbs] at h hn ⊢; exact satT_of_satU d h hn
  | .fix ds _, _, h, hn => by simp only [satS, satSU, noLimbs] at h hn ⊢; exact satD_of_satUD ds h hn
theorem satL_of_satUL : ∀ as : List LBTerm, satUL as = true → noLimbsL as = true → satL as = true
  | [], _, _ => rfl
  | a :: as, h, hn => by
    simp only [satL, satUL, noLimbsL, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU a h.1 hn.1, satL_of_satUL as h.2 hn.2⟩
theorem satB_of_satUB : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    noLimbsB bs = true → satB bs = true
  | [], _, _ => rfl
  | (_, b) :: bs, h, hn => by
    simp only [satB, satUB, noLimbsB, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU b h.1 hn.1, satB_of_satUB bs h.2 hn.2⟩
theorem satD_of_satUD : ∀ ds : List (@FixDef LBTerm), satUD ds = true → noLimbsD ds = true →
    satD ds = true
  | [], _, _ => rfl
  | d :: ds, h, hn => by
    simp only [satD, satUD, noLimbsD, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU _ h.1 hn.1, satD_of_satUD ds h.2 hn.2⟩
end

/-- More further arguments preserve `satSU`. -/
theorem satSU_mono : ∀ {t : LBTerm} {j k : Nat}, j ≤ k → satSU j t = true → satSU k t = true
  | .const c, j, k, hjk, h => by simp only [satSU, decide_eq_true_eq] at h ⊢; omega
  | .app f a, j, k, hjk, h => by
    simp only [satSU, Bool.and_eq_true] at h ⊢
    exact ⟨satSU_mono (Nat.succ_le_succ hjk) h.1, h.2⟩
  | .box, _, _, _, _ | .bvar _, _, _, _, _ | .fvar _, _, _, _, _ | .prim _, _, _, _, _ => rfl
  | .lambda _ _, _, _, _, h | .letIn _ _ _, _, _, _, h | .construct _ _ _, _, _, _, h
  | .case _ _ _, _, _, _, h | .proj _ _, _, _, _, h | .fix _ _, _, _, _, h => h

/-- `satSU` is weaker than `satU`. -/
theorem satSU_of_satU : ∀ (t : LBTerm) {k : Nat}, satU t = true → satSU k t = true
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .const _, _, h => by
    simp only [satU, Option.isNone_iff_eq_none] at h
    simp [satSU, axAr_none h]
  | .lambda _ _, _, h | .letIn _ _ _, _, h | .construct _ _ _, _, h | .case _ _ _, _, h
  | .proj _ _, _, h | .fix _ _, _, h => h
  | .app f a, k, h => by
    simp only [satU, satSU, Bool.and_eq_true] at h ⊢
    exact ⟨satSU_mono (by omega) h.1, h.2⟩

/-- An application of a head with `satSU` for one more argument to a `satU` argument. -/
theorem satSU_app {k : Nat} {f a : LBTerm} (hf : satSU (k + 1) f = true) (ha : satU a = true) :
    satSU k (.app f a) = true := by
  simp only [satSU, Bool.and_eq_true]; exact ⟨hf, ha⟩

end Middle.LBoxWf
