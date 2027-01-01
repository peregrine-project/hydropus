import Middle.Shrink.Unrec.Val
import Middle.LBoxWf.M6
import Pipeline.Spec.Compose

/-!
# A recursor without its induction hypotheses is a `case`: the stage

`ufProg` and `unrecProg n` satisfy `LBoxStage_statement`: they preserve `WfLB` and simulate the strict evaluation, with the identity on
encodings of numbers (`ufProg_stage`, `unrecProg_stage`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Middle.LBoxWf Pipeline.Spec

namespace Middle.Unrec

open Middle.LBoxNat (isLimbs)

/-! ## The shapes of `ufT` -/

theorem ufD_length : ∀ ds : List (@FixDef LBTerm), (ufD ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => congrArg (· + 1) (ufD_length ds)

theorem ufD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → (ufD ds)[i]? = some ⟨d.name, ufT d.body, d.principalArgIdx⟩
  | [], _, _, h => by simp at h
  | ⟨_, _, _⟩ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | ⟨_, _, _⟩ :: ds, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [ufD, List.getElem?_cons_succ]
    exact ufD_get h

/-- The member that `ufT` puts in the place of its block. -/
theorem ufHead_eq {ds : List (@FixDef LBTerm)} {i : Nat} (h : ufOK ds i = true) :
    ∃ nm na b, (ufD ds)[i]? = some ⟨nm, .lambda na b, 0⟩ ∧ ufHead (ufD ds) i = .lambda na (lowN (ufD ds).length b) := by
  obtain ⟨nm, na, b, he, -, -⟩ := ufOK_eq h
  have := ufD_get he
  simp only [ufT] at this
  exact ⟨_, _, _, this, by simp only [ufHead, this]⟩

/-- `ufT` below the head of the application that `nrOK` finds. -/
theorem ufT_app3 {r : NRec} {m z b : LBTerm} {na nc : BinderName} :
    ufT (.app (.app (.app r.fix m) z) (.lambda na (.lambda nc b))) =
      .app (.app (.app (ufT r.fix) (ufT m)) (ufT z)) (.lambda na (.lambda nc (ufT b))) := by
  simp [ufT, NRec.fix, NRec.fn, nrOK, satOK, nargs, EraseProof.headOf]

/-- `ufHead` is a member with a λ, or the fixpoint. -/
theorem ufHead_cases (ds : List (@FixDef LBTerm)) (i : Nat) : ufHead ds i = .fix ds i ∨
    ∃ nm na b r, ds[i]? = some ⟨nm, .lambda na b, r⟩ ∧ ufHead ds i = .lambda na (lowN ds.length b) := by
  unfold ufHead
  split
  · rename_i h; exact .inr ⟨_, _, _, _, h, rfl⟩
  · exact .inl rfl

/-! ## No binder `limbs` -/

theorem noLimbs_lowN : ∀ (n : Nat) (b : LBTerm), noLimbs b = true → noLimbs (lowN n b) = true
  | 0, _, h => h
  | n + 1, b, h => noLimbs_lowN n _ (noLimbs_csubst rfl b 1 h)

theorem noLimbsD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm}, noLimbsD ds = true →
    ds[i]? = some d → noLimbs d.body = true
  | [], _, _, _, h => by simp at h
  | ⟨_, _, _⟩ :: _, 0, _, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [noLimbsD, Bool.and_eq_true] at hc
    exact hc.1
  | ⟨_, _, _⟩ :: ds, i + 1, _, hc, h => by
    simp only [noLimbsD, Bool.and_eq_true] at hc
    exact noLimbsD_get (ds := ds) hc.2 (by simpa using h)

theorem nofix_noLimbs {r : NRec} (h : noLimbs r.fix = true) : noLimbs r.nofix = true := by
  simp only [NRec.fix, NRec.nofix, NRec.fn, NRec.body, NRec.self, noLimbs, noLimbsD, noLimbsB, Bool.and_eq_true] at h ⊢
  simp_all

theorem openHead_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (openHead t) = true
  | .app f a, h => by
    simp only [noLimbs, openHead, Bool.and_eq_true] at h ⊢; exact ⟨openHead_noLimbs f h.1, h.2⟩
  | .fix ds i, h => by
    rcases ufHead_cases ds i with e | ⟨nm, na, b, r, he, e⟩ <;> simp only [openHead, e]
    · exact h
    · have := noLimbsD_get (by simpa only [noLimbs] using h) he
      simp only [noLimbs, Bool.and_eq_true] at this ⊢
      exact ⟨this.1, noLimbs_lowN _ _ this.2⟩
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h | .lambda _ _, h | .letIn _ _ _, h | .construct _ _ _, h
  | .case _ _ _, h | .proj _ _, h => h

mutual
theorem ufT_noLimbs : ∀ t : LBTerm, noLimbs t = true → noLimbs (ufT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by
    simp only [noLimbs, ufT, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ufT_noLimbs b h.2⟩
  | .letIn _ b c, h => by
    simp only [noLimbs, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_noLimbs b h.1, ufT_noLimbs c h.2⟩
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    have hf := ufT_noLimbs f h.1
    have ha := ufT_noLimbs a h.2
    rw [ufT]
    split
    · rename_i r hr
      obtain ⟨m, z, na, nc, b, rfl, -, -, -⟩ := nrOK_eq hr
      have hn := h.1
      rw [ufT_natrec]
      rw [ufT_app3] at hf
      simp only [noLimbs_app, Bool.and_eq_true] at hf hn ⊢
      exact ⟨⟨⟨⟨nofix_noLimbs hn.1.1.1, hf.1.1.2⟩, hf.1.2⟩, hf.2⟩, ha⟩
    · split <;> simp only [noLimbs, Bool.and_eq_true]
      · exact ⟨openHead_noLimbs _ hf, ha⟩
      · exact ⟨hf, ha⟩
  | .construct _ _ as, h => by simp only [noLimbs, ufT] at h ⊢; exact ufL_noLimbs as h
  | .case _ d bs, h => by
    simp only [noLimbs, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_noLimbs d h.1, ufB_noLimbs bs h.2⟩
  | .proj _ d, h => by simp only [noLimbs, ufT] at h ⊢; exact ufT_noLimbs d h
  | .fix ds i, h => by
    simp only [noLimbs] at h
    have hd := ufD_noLimbs ds h
    simp only [ufT]
    split
    · rename_i hu
      obtain ⟨nm, na, b, he, e⟩ := ufHead_eq hu
      have := noLimbsD_get hd he
      rw [e]
      simp only [noLimbs, Bool.and_eq_true] at this ⊢
      exact ⟨this.1, noLimbs_lowN _ _ this.2⟩
    · simp only [noLimbs]; exact hd
theorem ufL_noLimbs : ∀ as : List LBTerm, noLimbsL as = true → noLimbsL (ufL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [noLimbsL, ufL, Bool.and_eq_true] at h ⊢; exact ⟨ufT_noLimbs a h.1, ufL_noLimbs as h.2⟩
theorem ufB_noLimbs : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → noLimbsB (ufB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [noLimbsB, ufB, Bool.and_eq_true] at h ⊢; exact ⟨ufT_noLimbs b h.1, ufB_noLimbs bs h.2⟩
theorem ufD_noLimbs : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → noLimbsD (ufD ds) = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, ufD, Bool.and_eq_true] at h ⊢; exact ⟨ufT_noLimbs b h.1, ufD_noLimbs ds h.2⟩
end

/-! ## Guardedness -/

theorem wfix_lowN : ∀ (n : Nat) (b : LBTerm), G0.wfix b = true → G0.wfix (lowN n b) = true
  | 0, _, h => h
  | n + 1, b, h => wfix_lowN n _ (G0.wfix_csubst .box rfl 1 b h)

theorem wfixD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm}, G0.wfixD ds = true →
    ds[i]? = some d → G0.wfix d.body = true
  | [], _, _, _, h => by simp at h
  | ⟨_, _, _⟩ :: _, 0, _, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [G0.wfixD, Bool.and_eq_true] at hc
    exact hc.1.2
  | ⟨_, _, _⟩ :: ds, i + 1, _, hc, h => by
    simp only [G0.wfixD, Bool.and_eq_true] at hc
    exact wfixD_get (ds := ds) hc.2 (by simpa using h)

theorem nofix_wfix (r : NRec) : G0.wfix r.nofix = true := by
  simp [NRec.nofix, NRec.fn, NRec.body, G0.wfix, G0.wfixB]

theorem openHead_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (openHead t) = true
  | .app f a, h => by
    simp only [G0.wfix, openHead, Bool.and_eq_true] at h ⊢; exact ⟨openHead_wfix f h.1, h.2⟩
  | .fix ds i, h => by
    rcases ufHead_cases ds i with e | ⟨nm, na, b, r, he, e⟩ <;> simp only [openHead, e]
    · exact h
    · have := wfixD_get (by simpa only [G0.wfix] using h) he
      simp only [G0.wfix] at this ⊢
      exact wfix_lowN _ _ this
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h | .lambda _ _, h | .letIn _ _ _, h | .construct _ _ _, h
  | .case _ _ _, h | .proj _ _, h => h

theorem ufT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true → G0.lamsAtLeast r (ufT t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, ufT] at h ⊢; exact ufT_lamsAtLeast r b h

mutual
theorem ufT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (ufT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, ufT] at h ⊢; exact ufT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_wfix b h.1, ufT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    have hf := ufT_wfix f h.1
    have ha := ufT_wfix a h.2
    rw [ufT]
    split
    · rename_i r hr
      obtain ⟨m, z, na, nc, b, rfl, -, -, -⟩ := nrOK_eq hr
      rw [ufT_natrec]
      rw [ufT_app3] at hf
      simp only [G0.wfix, Bool.and_eq_true] at hf ⊢
      exact ⟨⟨⟨⟨nofix_wfix r, hf.1.1.2⟩, hf.1.2⟩, hf.2⟩, ha⟩
    · split <;> simp only [G0.wfix, Bool.and_eq_true]
      · exact ⟨openHead_wfix _ hf, ha⟩
      · exact ⟨hf, ha⟩
  | .construct _ _ as, h => by simp only [G0.wfix, ufT] at h ⊢; exact ufL_wfix as h
  | .case _ d bs, h => by
    simp only [G0.wfix, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_wfix d h.1, ufB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, ufT] at h ⊢; exact ufT_wfix d h
  | .fix ds i, h => by
    simp only [G0.wfix] at h
    have hd := ufD_wfix ds h
    simp only [ufT]
    split
    · rename_i hu
      obtain ⟨nm, na, b, he, e⟩ := ufHead_eq hu
      have := wfixD_get hd he
      rw [e]
      simp only [G0.wfix] at this ⊢
      exact wfix_lowN _ _ this
    · simp only [G0.wfix]; exact hd
theorem ufL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (ufL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, ufL, Bool.and_eq_true] at h ⊢; exact ⟨ufT_wfix a h.1, ufL_wfix as h.2⟩
theorem ufB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true → G0.wfixB (ufB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, ufB, Bool.and_eq_true] at h ⊢; exact ⟨ufT_wfix b h.1, ufB_wfix bs h.2⟩
theorem ufD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (ufD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, ufD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, ufT_wfix b h.1.2⟩, ufD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (ufT_lamsAtLeast r b h0)
end

/-! ## Saturation -/

theorem satU_lowN : ∀ (n : Nat) (b : LBTerm), satU b = true → satU (lowN n b) = true
  | 0, _, h => h
  | n + 1, b, h => satU_lowN n _ (by rw [← subst_closed (v := .box) rfl]; exact satU_subst rfl b 1 h)

theorem satUD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm}, satUD ds = true →
    ds[i]? = some d → satU d.body = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [satUD, Bool.and_eq_true] at hc
    exact hc.1
  | _ :: ds, i + 1, _, hc, h => by
    simp only [satUD, Bool.and_eq_true] at hc
    exact satUD_get (ds := ds) hc.2 (by simpa using h)

theorem nofix_satU {r : NRec} {j k : Nat} (h : satSU j r.fix = true) : satSU k r.nofix = true := by
  simp only [NRec.fix, NRec.nofix, NRec.fn, NRec.body, NRec.self, satSU, satU, satUD, satUB, Bool.and_eq_true] at h ⊢
  simp_all

theorem satU_ufHead {ds : List (@FixDef LBTerm)} {i : Nat} (hu : ufOK ds i = true) (hd : satUD (ufD ds) = true) :
    satU (ufHead (ufD ds) i) = true := by
  obtain ⟨nm, na, b, he, e⟩ := ufHead_eq hu
  have := satUD_get hd he
  rw [e]
  simp only [satU] at this ⊢
  exact satU_lowN _ _ this

theorem satSU_natrec {r : NRec} {m z b : LBTerm} {na nc : BinderName} {j k : Nat} (h : satSU j r.fix = true)
    (hf : satSU k (ufT (.app (.app (.app r.fix m) z) (.lambda na (.lambda nc b)))) = true)
    (hr : ∃ ds i, ufT r.fix = .fix ds i) :
    satSU k (.app (.app (.app r.nofix (ufT m)) (ufT z)) (.lambda na (.lambda nc (ufT b)))) = true := by
  obtain ⟨ds, i, e⟩ := hr
  rw [ufT_app3, e] at hf
  simp only [satSU, Bool.and_eq_true] at hf
  exact satSU_app (satSU_app (satSU_app (nofix_satU h) hf.1.1.2) hf.1.2) hf.2

theorem ufT_fix_fix (r : NRec) : ∃ ds i, ufT r.fix = .fix ds i := by
  refine ⟨ufD [⟨r.nm, r.fn NRec.self, 3⟩], 0, ?_⟩
  simp [NRec.fix, NRec.fn, ufT, ufOK]

/-- The parts of a saturated application that `nrOK` finds. -/
theorem satSU_fix {r : NRec} {m z s : LBTerm} {k : Nat} (h : satSU k (.app (.app (.app r.fix m) z) s) = true) :
    satSU (k + 1 + 1 + 1) r.fix = true := by
  simp only [satSU, Bool.and_eq_true] at h
  exact h.1.1.1

theorem openHead_satSU : ∀ (t : LBTerm) (k : Nat), satSU k t = true → satSU k (openHead t) = true
  | .app f a, k, h => by
    simp only [satSU, Bool.and_eq_true] at h
    exact satSU_app (openHead_satSU f (k + 1) h.1) h.2
  | .fix ds i, _, h => by
    rcases ufHead_cases ds i with e | ⟨nm, na, b, r, he, e⟩ <;> simp only [openHead, e]
    · exact h
    · have := satUD_get (by simpa only [satSU] using h) he
      simp only [satU, satSU] at this ⊢
      exact satU_lowN _ _ this
  | .box, _, h | .bvar _, _, h | .fvar _, _, h | .prim _, _, h | .const _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h
  | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h => h

mutual
theorem ufT_satU : ∀ t : LBTerm, satU t = true → satU (ufT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, ufT] at h ⊢; exact ufT_satU b h
  | .letIn _ b c, h => by
    simp only [satU, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU b h.1, ufT_satU c h.2⟩
  | .app f a, h => by
    simp only [satU, Bool.and_eq_true] at h
    have hf := ufT_satSU f 1 h.1
    have ha := ufT_satU a h.2
    rw [ufT]
    split
    · rename_i r hr
      obtain ⟨m, z, na, nc, b, rfl, -, -, -⟩ := nrOK_eq hr
      rw [ufT_natrec, satU, Bool.and_eq_true]
      exact ⟨satSU_natrec (satSU_fix h.1) hf (ufT_fix_fix r), ha⟩
    · split <;> rw [satU, Bool.and_eq_true]
      · exact ⟨openHead_satSU _ _ hf, ha⟩
      · exact ⟨hf, ha⟩
  | .construct _ _ as, h => by simp only [satU, ufT] at h ⊢; exact ufL_satU as h
  | .case _ d bs, h => by
    simp only [satU, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU d h.1, ufB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satU, ufT] at h ⊢; exact ufT_satU d h
  | .fix ds i, h => by
    simp only [satU] at h
    have hd := ufD_satU ds h
    simp only [ufT]
    split
    · rename_i hu; exact satU_ufHead hu hd
    · simp only [satU]; exact hd
theorem ufT_satSU : ∀ (t : LBTerm) (k : Nat), satSU k t = true → satSU k (ufT t) = true
  | .box, _, h | .bvar _, _, h | .fvar _, _, h | .prim _, _, h | .const _, _, h => h
  | .lambda _ b, _, h => by simp only [satSU, ufT] at h ⊢; exact ufT_satU b h
  | .letIn _ b c, _, h => by
    simp only [satSU, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU b h.1, ufT_satU c h.2⟩
  | .app f a, k, h => by
    simp only [satSU, Bool.and_eq_true] at h
    have hf := ufT_satSU f (k + 1) h.1
    have ha := ufT_satU a h.2
    rw [ufT]
    split
    · rename_i r hr
      obtain ⟨m, z, na, nc, b, rfl, -, -, -⟩ := nrOK_eq hr
      rw [ufT_natrec]
      exact satSU_app (satSU_natrec (satSU_fix h.1) hf (ufT_fix_fix r)) ha
    · split
      · exact satSU_app (openHead_satSU _ _ hf) ha
      · exact satSU_app hf ha
  | .construct _ _ as, _, h => by simp only [satSU, ufT] at h ⊢; exact ufL_satU as h
  | .case _ d bs, _, h => by
    simp only [satSU, ufT, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU d h.1, ufB_satU bs h.2⟩
  | .proj _ d, _, h => by simp only [satSU, ufT] at h ⊢; exact ufT_satU d h
  | .fix ds i, _, h => by
    simp only [satSU] at h
    have hd := ufD_satU ds h
    simp only [ufT]
    split
    · rename_i hu; exact satSU_of_satU _ (satU_ufHead hu hd)
    · simp only [satSU]; exact hd
theorem ufL_satU : ∀ as : List LBTerm, satUL as = true → satUL (ufL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, ufL, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU a h.1, ufL_satU as h.2⟩
theorem ufB_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true → satUB (ufB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, ufB, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU b h.1, ufB_satU bs h.2⟩
theorem ufD_satU : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (ufD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, ufD, Bool.and_eq_true] at h ⊢; exact ⟨ufT_satU b h.1, ufD_satU ds h.2⟩
end

/-! ## The stages -/

/-- `ufProg` preserves `WfLB`. -/
theorem wfLB_ufProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (ufProg p) := by
  obtain ⟨L, t⟩ := p
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have e : ufProg (L, t) = (PG.mapBodies ufT L ++ [], ufT t) := by simp [ufProg]
  rw [e]
  have hn : noLimbsProg (PG.mapBodies ufT L ++ [], ufT t) = true := by
    simp only [noLimbsProg, Bool.and_eq_true]
    exact ⟨ufT_noLimbs t hnl.1, envNoLimbsB_mapApp hnl.2 ufT_noLimbs rfl⟩
  refine wfLB_mapApp h (fun kn cb b hl hb => ?_) NewOK.nil
    ((ufT_uf t hnl.1).closedn 0 h.closed) (ufT_wfix t h.wfix)
    (satT_of_satU _ (ufT_satU t (satU_of_satT t h.sat)) (ufT_noLimbs t hnl.1)) hn
  have hbn := hE kn cb b hl hb
  exact ⟨(ufT_uf b hbn).closedn 0 (h.bodies kn cb b hl hb), ufT_wfix b (h.lenvWfix kn cb b hl hb),
    satT_of_satU _ (ufT_satU b (satU_of_satT b (h.satL kn cb b hl hb))) (ufT_noLimbs b hbn)⟩

/-- **`ufProg` is a λ□ stage.** -/
theorem ufProg_stage : LBoxStage_statement fun p => some (ufProg p) := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_ufProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    obtain ⟨v', ev, sv⟩ := uf_eval hp.bodies hp.rgood (ufProg_env (envNoLimbs_of_B hnl.2)) hv hp.closed (ufT_uf p.2 hnl.1)
    refine ⟨v', ev, fun n hn => ?_⟩
    subst hn
    exact rarg_uf_eq (rarg_enc (I := fun _ => false) n) sv

/-- `unrecK k` is a λ□ stage for every number of rounds. -/
theorem unrecK_stage (k : Nat) : LBoxStage_statement fun p => some (unrecK k p) :=
  lboxStage_comp (lboxStage_comp (lboxStage_comp m1 ufProg_stage) (m2 k)) ufProg_stage

/-- **`unrecProg n` is a λ□ stage**: recursors that do not use their induction hypotheses are case distinctions. -/
theorem unrecProg_stage (n : Nat) : LBoxStage_statement fun p => some (unrecProg n p) :=
  ⟨fun p => (unrecK_stage (ufRounds n p)).1 p, fun p => (unrecK_stage (ufRounds n p)).2 p⟩

end Middle.Unrec
