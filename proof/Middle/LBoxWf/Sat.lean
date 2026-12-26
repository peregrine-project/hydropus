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
  | .app f a => satHU f && satU a
  | .construct _ _ args => satUL args
  | .case _ d brs => satU d && satUB brs
  | .proj _ d => satU d
  | .fix defs _ => satUD defs
/-- `satH` without `limbsOK`. -/
def satHU : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone || axAr c == 1
  | .lambda _ b => satU b
  | .letIn _ b b' => satU b && satU b'
  | .app (.const c) a => ((natOpOf c).isNone || axAr c == 1 || axAr c == 2) && satU a
  | .app f a => satHU f && satU a
  | .construct _ _ args => satUL args
  | .case _ d brs => satU d && satUB brs
  | .proj _ d => satU d
  | .fix defs _ => satUD defs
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

theorem satH_app_ne {f a : LBTerm} (hf : ∀ c, f ≠ .const c) : satH (.app f a) = (satH f && satT a) := by
  cases f <;> first | rfl | exact absurd rfl (hf _)

theorem satHU_app_ne {f a : LBTerm} (hf : ∀ c, f ≠ .const c) :
    satHU (.app f a) = (satHU f && satU a) := by
  cases f <;> first | rfl | exact absurd rfl (hf _)

mutual
theorem satU_of_satT : ∀ t : LBTerm, satT t = true → satU t = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const _, h => h
  | .lambda _ b, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact satU_of_satT b h.2
  | .letIn _ b c, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT b h.1, satU_of_satT c h.2⟩
  | .app f a, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satHU_of_satH f h.1, satU_of_satT a h.2⟩
  | .construct _ _ as, h => by simp only [satT, satU] at h ⊢; exact satUL_of_satL as h
  | .case _ d bs, h => by
    simp only [satT, satU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT d h.1, satUB_of_satB bs h.2⟩
  | .proj _ d, h => by simp only [satT, satU] at h ⊢; exact satU_of_satT d h
  | .fix ds _, h => by simp only [satT, satU] at h ⊢; exact satUD_of_satD ds h
theorem satHU_of_satH : ∀ t : LBTerm, satH t = true → satHU t = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const _, h => h
  | .lambda _ b, h => by
    simp only [satH, satHU, Bool.and_eq_true] at h ⊢; exact satU_of_satT b h.2
  | .letIn _ b c, h => by
    simp only [satH, satHU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT b h.1, satU_of_satT c h.2⟩
  | .app f a, h => by
    cases f with
    | const c =>
      simp only [satH, satHU, Bool.and_eq_true] at h ⊢; exact ⟨h.1, satU_of_satT a h.2⟩
    | _ =>
      rw [satH_app_ne (fun _ h => by cases h)] at h
      rw [satHU_app_ne (fun _ h => by cases h)]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨satHU_of_satH _ h.1, satU_of_satT a h.2⟩
  | .construct _ _ as, h => by simp only [satH, satHU] at h ⊢; exact satUL_of_satL as h
  | .case _ d bs, h => by
    simp only [satH, satHU, Bool.and_eq_true] at h ⊢; exact ⟨satU_of_satT d h.1, satUB_of_satB bs h.2⟩
  | .proj _ d, h => by simp only [satH, satHU] at h ⊢; exact satU_of_satT d h
  | .fix ds _, h => by simp only [satH, satHU] at h ⊢; exact satUD_of_satD ds h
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
    exact ⟨satH_of_satHU f h.1 hn.1, satT_of_satU a h.2 hn.2⟩
  | .construct _ _ as, h, hn => by
    simp only [satT, satU, noLimbs] at h hn ⊢; exact satL_of_satUL as h hn
  | .case _ d bs, h, hn => by
    simp only [satT, satU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU d h.1 hn.1, satB_of_satUB bs h.2 hn.2⟩
  | .proj _ d, h, hn => by simp only [satT, satU, noLimbs] at h hn ⊢; exact satT_of_satU d h hn
  | .fix ds _, h, hn => by simp only [satT, satU, noLimbs] at h hn ⊢; exact satD_of_satUD ds h hn
theorem satH_of_satHU : ∀ t : LBTerm, satHU t = true → noLimbs t = true → satH t = true
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .const _, h, _ => h
  | .lambda na b, h, hn => by
    simp only [satH, satHU, noLimbs, Bool.and_eq_true, Bool.not_eq_true'] at h hn ⊢
    exact ⟨limbsOK_of_isLimbs hn.1, satT_of_satU b h hn.2⟩
  | .letIn _ b c, h, hn => by
    simp only [satH, satHU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU b h.1 hn.1, satT_of_satU c h.2 hn.2⟩
  | .app f a, h, hn => by
    cases f with
    | const c =>
      simp only [satH, satHU, noLimbs, Bool.and_eq_true] at h hn ⊢
      exact ⟨h.1, satT_of_satU a h.2 hn.2⟩
    | _ =>
      rw [satHU_app_ne (fun _ h => by cases h)] at h
      rw [satH_app_ne (fun _ h => by cases h)]
      rw [noLimbs_app] at hn
      simp only [Bool.and_eq_true] at h hn ⊢
      exact ⟨satH_of_satHU _ h.1 hn.1, satT_of_satU a h.2 hn.2⟩
  | .construct _ _ as, h, hn => by
    simp only [satH, satHU, noLimbs] at h hn ⊢; exact satL_of_satUL as h hn
  | .case _ d bs, h, hn => by
    simp only [satH, satHU, noLimbs, Bool.and_eq_true] at h hn ⊢
    exact ⟨satT_of_satU d h.1 hn.1, satB_of_satUB bs h.2 hn.2⟩
  | .proj _ d, h, hn => by simp only [satH, satHU, noLimbs] at h hn ⊢; exact satT_of_satU d h hn
  | .fix ds _, h, hn => by simp only [satH, satHU, noLimbs] at h hn ⊢; exact satD_of_satUD ds h hn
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

/-- `satHU` is weaker than `satU`. -/
theorem satHU_of_satU : ∀ t : LBTerm, satU t = true → satHU t = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const _, h => by simp only [satU, satHU, Bool.or_eq_true] at h ⊢; exact .inl h
  | .lambda _ _, h | .letIn _ _ _, h | .construct _ _ _, h | .case _ _ _, h | .proj _ _, h
  | .fix _ _, h => h
  | .app f a, h => by
    cases f with
    | const c =>
      simp only [satU, satHU, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      rcases h.1 with h1 | h1
      · exact ⟨.inl (.inl h1), h.2⟩
      · exact ⟨.inl (.inr h1), h.2⟩
    | _ => exact h

/-- An application of a `satHU` head to a `satU` argument is `satHU`. -/
theorem satHU_app {f a : LBTerm} (hf : satHU f = true) (ha : satU a = true) :
    satHU (.app f a) = true := by
  cases f with
  | const c =>
    simp only [satHU, Bool.and_eq_true, Bool.or_eq_true] at hf ⊢
    rcases hf with h | h
    · exact ⟨.inl (.inl h), ha⟩
    · exact ⟨.inl (.inr h), ha⟩
  | _ => rw [satHU_app_ne (fun _ h => by cases h)]; simp only [Bool.and_eq_true]; exact ⟨hf, ha⟩

end Middle.LBoxWf
