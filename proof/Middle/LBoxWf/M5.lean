import Middle.LBoxWf.M4

/-!
# M5, CSE at arguments (`cseProg`): `WfLB` and the simulation

`cseT` rewrites `f a`, when the computation `a` (`cseWorth`) occurs in `f`, into
`let x := a in F x` with `F := absT a 0 f` (`f = subst a 0 F`, checked). `absT` replaces
occurrences of `a` by variables: a variable is guarded and saturated in every position, and a λ
or a constant is never an occurrence of a computation, so `absT` keeps guardedness and
saturation (`absT_wf`). The simulation is `psStage_sim` (rule `cseArg` of `PSS`).

Counterpart: Peregrine's common-subexpression pass; the pipeline of CertiRocq's `LambdaANF`
has no such pass.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## `absT` -/

theorem lbLift_worth {a : LBTerm} (ha : PG.cseWorth a = true) (n k : Nat) :
    PG.cseWorth (lbLift n k a) = true := by
  cases a <;> simp_all [PG.cseWorth, lbLift]

theorem tEq_worth_false {a t : LBTerm} (ha : PG.cseWorth a = true) (ht : PG.cseWorth t = false) :
    LcnfProof.PassB.tEq t a = false := by
  cases h : LcnfProof.PassB.tEq t a
  · rfl
  · rw [LcnfProof.PassB.tEq_sound _ _ h] at ht; rw [ht] at ha; cases ha

section
variable {a : LBTerm}

theorem absT_lambda (ha : PG.cseWorth a = true) (j : Nat) (na : BinderName) (b : LBTerm) :
    PG.absT a j (.lambda na b) = .lambda na (PG.absT a (j + 1) b) := by
  rw [PG.absT, tEq_worth_false (lbLift_worth ha j 0) rfl]
  rfl

theorem absT_lamsAtLeast (ha : PG.cseWorth a = true) : ∀ (r : Nat) (t : LBTerm) (j : Nat),
    G0.lamsAtLeast r t = true → G0.lamsAtLeast r (PG.absT a j t) = true
  | 0, .lambda _ _, j, _ => by rw [absT_lambda ha]; rfl
  | r + 1, .lambda _ b, j, h => by
    rw [absT_lambda ha]; simp only [G0.lamsAtLeast] at h ⊢; exact absT_lamsAtLeast ha r b _ h

mutual
theorem absT_wfix (ha : PG.cseWorth a = true) : ∀ (t : LBTerm) (j : Nat), G0.wfix t = true →
    G0.wfix (PG.absT a j t) = true
  | .box, j, h | .bvar _, j, h | .fvar _, j, h | .prim _, j, h | .const _, j, h => by
    simp only [PG.absT]; split <;> (try split) <;> rfl
  | .lambda _ b, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix] at h ⊢; exact absT_wfix ha b _ h
  | .letIn _ b c, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨absT_wfix ha b _ h.1, absT_wfix ha c _ h.2⟩
  | .app f x, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨absT_wfix ha f _ h.1, absT_wfix ha x _ h.2⟩
  | .construct _ _ as, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix] at h ⊢; exact absL_wfix ha as _ h
  | .case _ d bs, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨absT_wfix ha d _ h.1, absB_wfix ha bs _ h.2⟩
  | .proj _ d, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix] at h ⊢; exact absT_wfix ha d _ h
  | .fix ds _, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [G0.wfix] at h ⊢; exact absD_wfix ha ds _ h
theorem absL_wfix (ha : PG.cseWorth a = true) : ∀ (as : List LBTerm) (j : Nat), G0.wfixL as = true →
    G0.wfixL (PG.absL a j as) = true
  | [], _, _ => rfl
  | x :: as, j, h => by
    simp only [G0.wfixL, PG.absL, Bool.and_eq_true] at h ⊢; exact ⟨absT_wfix ha x _ h.1, absL_wfix ha as _ h.2⟩
theorem absB_wfix (ha : PG.cseWorth a = true) : ∀ (bs : List (List BinderName × LBTerm)) (j : Nat),
    G0.wfixB bs = true → G0.wfixB (PG.absB a j bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [G0.wfixB, PG.absB, Bool.and_eq_true] at h ⊢; exact ⟨absT_wfix ha b _ h.1, absB_wfix ha bs _ h.2⟩
theorem absD_wfix (ha : PG.cseWorth a = true) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    G0.wfixD ds = true → G0.wfixD (PG.absD a j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, r⟩ :: ds, j, h => by
    simp only [G0.wfixD, PG.absD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, absT_wfix ha b _ h.1.2⟩, absD_wfix ha ds _ h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (absT_lamsAtLeast ha r b _ h0)
end

theorem absT_const (ha : PG.cseWorth a = true) (j : Nat) (c : Kername) :
    PG.absT a j (.const c) = .const c := by
  have e := tEq_worth_false (lbLift_worth ha j 0) (show PG.cseWorth (.const c) = false from rfl)
  simp only [PG.absT, e, Bool.false_eq_true, ite_false]

mutual
theorem absT_satU (ha : PG.cseWorth a = true) : ∀ (t : LBTerm) (j : Nat), satU t = true →
    satU (PG.absT a j t) = true
  | .box, j, h | .bvar _, j, h | .fvar _, j, h | .prim _, j, h => by
    simp only [PG.absT]; split <;> (try split) <;> rfl
  | .const c, j, h => by rw [absT_const ha]; exact h
  | .lambda _ b, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU] at h ⊢; exact absT_satU ha b _ h
  | .letIn _ b c, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha b _ h.1, absT_satU ha c _ h.2⟩
  | .app f x, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU, Bool.and_eq_true] at h ⊢; exact ⟨absT_satHU ha f _ h.1, absT_satU ha x _ h.2⟩
  | .construct _ _ as, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU] at h ⊢; exact absL_satU ha as _ h
  | .case _ d bs, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha d _ h.1, absB_satU ha bs _ h.2⟩
  | .proj _ d, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU] at h ⊢; exact absT_satU ha d _ h
  | .fix ds _, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satU] at h ⊢; exact absD_satU ha ds _ h
theorem absT_satHU (ha : PG.cseWorth a = true) : ∀ (t : LBTerm) (j : Nat), satHU t = true →
    satHU (PG.absT a j t) = true
  | .box, j, h | .bvar _, j, h | .fvar _, j, h | .prim _, j, h => by
    simp only [PG.absT]; split <;> (try split) <;> rfl
  | .const c, j, h => by rw [absT_const ha]; exact h
  | .lambda _ b, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU] at h ⊢; exact absT_satU ha b _ h
  | .letIn _ b c, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha b _ h.1, absT_satU ha c _ h.2⟩
  | .app f x, j, h => by
    rw [PG.absT]; split
    · rfl
    · by_cases hc : ∃ c, f = .const c
      · obtain ⟨c, hfc⟩ := hc
        have h' : satHU (.app (.const c) x) = true := by rw [← hfc]; exact h
        simp only [satHU, Bool.and_eq_true] at h'
        have e : PG.absT a j f = .const c := by rw [hfc, absT_const ha]
        rw [e]
        simp only [satHU, Bool.and_eq_true]
        exact ⟨h'.1, absT_satU ha x _ h'.2⟩
      · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
        rw [satHU_app_ne hf', Bool.and_eq_true] at h
        exact satHU_app (absT_satHU ha f _ h.1) (absT_satU ha x _ h.2)
  | .construct _ _ as, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU] at h ⊢; exact absL_satU ha as _ h
  | .case _ d bs, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha d _ h.1, absB_satU ha bs _ h.2⟩
  | .proj _ d, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU] at h ⊢; exact absT_satU ha d _ h
  | .fix ds _, j, h => by
    rw [PG.absT]; split
    · rfl
    · simp only [satHU] at h ⊢; exact absD_satU ha ds _ h
theorem absL_satU (ha : PG.cseWorth a = true) : ∀ (as : List LBTerm) (j : Nat), satUL as = true →
    satUL (PG.absL a j as) = true
  | [], _, _ => rfl
  | x :: as, j, h => by
    simp only [satUL, PG.absL, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha x _ h.1, absL_satU ha as _ h.2⟩
theorem absB_satU (ha : PG.cseWorth a = true) : ∀ (bs : List (List BinderName × LBTerm)) (j : Nat),
    satUB bs = true → satUB (PG.absB a j bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [satUB, PG.absB, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha b _ h.1, absB_satU ha bs _ h.2⟩
theorem absD_satU (ha : PG.cseWorth a = true) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    satUD ds = true → satUD (PG.absD a j ds) = true
  | [], _, _ => rfl
  | ⟨_, b, r⟩ :: ds, j, h => by
    simp only [satUD, PG.absD, Bool.and_eq_true] at h ⊢; exact ⟨absT_satU ha b _ h.1, absD_satU ha ds _ h.2⟩
end

end

theorem cseAbs?_inv {f a F : LBTerm} (h : PG.cseAbs? f a = some F) :
    PG.cseWorth a = true ∧ F = PG.absT a 0 f := by
  unfold PG.cseAbs? at h
  split at h
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    simp only at h
    split at h
    · cases h; exact ⟨hw.1, rfl⟩
    · cases h
  · cases h

theorem cseAbs?_const {c : Kername} {a : LBTerm} : PG.cseAbs? (.const c) a = none := by
  unfold PG.cseAbs?
  split
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    have : PG.occursIn a (.const c) = false := by
      unfold PG.occursIn
      rw [absT_const hw.1]
      simp [lbLift, LcnfProof.PassB.tEq]
    rw [this] at hw; cases hw.2
  · rfl

/-! ## `cseT` -/

theorem cseT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.cseT t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.cseT] at h ⊢; exact cseT_lamsAtLeast r b h

mutual
theorem cseT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.cseT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.cseT] at h ⊢; exact cseT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_wfix b h.1, cseT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [PG.cseT]
    split
    · rename_i F e
      obtain ⟨hw, rfl⟩ := cseAbs?_inv e
      simp only [G0.wfix, Bool.and_eq_true]
      exact ⟨cseT_wfix a h.2, absT_wfix hw f 0 h.1, trivial⟩
    · simp only [G0.wfix, Bool.and_eq_true]; exact ⟨cseT_wfix f h.1, cseT_wfix a h.2⟩
  | .construct _ _ as, h => by simp only [G0.wfix, PG.cseT] at h ⊢; exact cseL_wfix as h
  | .case _ d bs, h => by
    simp only [G0.wfix, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_wfix d h.1, cseB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.cseT] at h ⊢; exact cseT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.cseT] at h ⊢; exact cseD_wfix ds h
theorem cseL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.cseL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.cseL, Bool.and_eq_true] at h ⊢; exact ⟨cseT_wfix a h.1, cseL_wfix as h.2⟩
theorem cseB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.cseB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.cseB, Bool.and_eq_true] at h ⊢; exact ⟨cseT_wfix b h.1, cseB_wfix bs h.2⟩
theorem cseD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (PG.cseD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.cseD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, cseT_wfix b h.1.2⟩, cseD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (cseT_lamsAtLeast r b h0)
end

mutual
theorem cseT_satU : ∀ t : LBTerm, satU t = true → satU (PG.cseT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.cseT] at h ⊢; exact cseT_satU b h
  | .letIn _ b c, h => by
    simp only [satU, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU b h.1, cseT_satU c h.2⟩
  | .app f a, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.cseT]
    split
    · rename_i F e
      obtain ⟨hw, rfl⟩ := cseAbs?_inv e
      simp only [satU, Bool.and_eq_true]
      exact ⟨cseT_satU a h.2, absT_satHU hw f 0 h.1, trivial⟩
    · simp only [satU, Bool.and_eq_true]; exact ⟨cseT_satHU f h.1, cseT_satU a h.2⟩
  | .construct _ _ as, h => by simp only [satU, PG.cseT] at h ⊢; exact cseL_satU as h
  | .case _ d bs, h => by
    simp only [satU, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU d h.1, cseB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.cseT] at h ⊢; exact cseT_satU d h
  | .fix ds _, h => by simp only [satU, PG.cseT] at h ⊢; exact cseD_satU ds h
theorem cseT_satHU : ∀ t : LBTerm, satHU t = true → satHU (PG.cseT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.cseT] at h ⊢; exact cseT_satU b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU b h.1, cseT_satU c h.2⟩
  | .app f a, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      simp only [satHU, Bool.and_eq_true] at h'
      have e : PG.cseT (.app f a) = .app (.const c) (PG.cseT a) := by
        rw [hfc]; simp only [PG.cseT, cseAbs?_const]
      rw [e]
      simp only [satHU, Bool.and_eq_true]
      exact ⟨h'.1, cseT_satU a h'.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [PG.cseT]
      split
      · rename_i F e
        obtain ⟨hw, rfl⟩ := cseAbs?_inv e
        simp only [satHU, satU, Bool.and_eq_true]
        exact ⟨cseT_satU a h.2, absT_satHU hw f 0 h.1, trivial⟩
      · exact satHU_app (cseT_satHU f h.1) (cseT_satU a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.cseT] at h ⊢; exact cseL_satU as h
  | .case _ d bs, h => by
    simp only [satHU, PG.cseT, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU d h.1, cseB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satHU, PG.cseT] at h ⊢; exact cseT_satU d h
  | .fix ds _, h => by simp only [satHU, PG.cseT] at h ⊢; exact cseD_satU ds h
theorem cseL_satU : ∀ as : List LBTerm, satUL as = true → satUL (PG.cseL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.cseL, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU a h.1, cseL_satU as h.2⟩
theorem cseB_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.cseB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.cseB, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU b h.1, cseB_satU bs h.2⟩
theorem cseD_satU : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.cseD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.cseD, Bool.and_eq_true] at h ⊢; exact ⟨cseT_satU b h.1, cseD_satU ds h.2⟩
end

/-! ## M5 -/

/-- **M5 preserves `WfLB`.** -/
theorem wfLB_cseProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.cseProg p) := by
  have e : PG.cseProg p = (PG.mapBodies PG.cseT p.1 ++ [], PG.cseT p.2) := by
    simp [PG.cseProg]
  rw [e]
  exact wfLB_map h (fun b hb => cseT_closedn b 0 hb) cseT_wfix cseT_satU cseT_noLimbs

/-- **M5** (`M5_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m5 : M5_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_cseProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_cseProg hp) (mapBodies_envS hL fun b hb => cseT_pss b hb)
      (cseT_pss p.2 hnl.1) hv

end Middle.LBoxWf
