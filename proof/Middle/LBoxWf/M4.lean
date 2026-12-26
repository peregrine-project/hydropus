import Middle.LBoxWf.M3

/-!
# M4, case/function permutation (`cfProg`): `WfLB` and the simulation

`cfT L` rewrites a `case` on a variable whose branches are all λs without fields into a λ over the
`case` of the bodies (`cfOk`); the λs of the branches become the new λ, so guardedness and
saturation are kept (`cfT_wf`). The simulation is `psStage_sim` (rule `caseFun` of
`PSS`).

Counterpart: Peregrine's case/function permutation; none in CertiRocq.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

section
variable {L : GlobalDeclarations}

theorem cfT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.cfT L t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.cfT] at h ⊢; exact cfT_lamsAtLeast r b h

mutual
theorem cfT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.cfT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.cfT] at h ⊢; exact cfT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.cfT, Bool.and_eq_true] at h ⊢; exact ⟨cfT_wfix b h.1, cfT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, PG.cfT, Bool.and_eq_true] at h ⊢; exact ⟨cfT_wfix f h.1, cfT_wfix a h.2⟩
  | .construct _ _ as, h => by simp only [G0.wfix, PG.cfT] at h ⊢; exact cfL_wfix as h
  | .case ip d bs, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [PG.cfT]
    split
    · simp only [G0.wfix, Bool.and_eq_true]
      exact ⟨by rw [wfix0_lbLift]; exact cfT_wfix d h.1, cfF_wfix bs h.2⟩
    · simp only [G0.wfix, Bool.and_eq_true]; exact ⟨cfT_wfix d h.1, cfB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.cfT] at h ⊢; exact cfT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.cfT] at h ⊢; exact cfD_wfix ds h
theorem cfL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.cfL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.cfL, Bool.and_eq_true] at h ⊢; exact ⟨cfT_wfix a h.1, cfL_wfix as h.2⟩
theorem cfB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.cfB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.cfB, Bool.and_eq_true] at h ⊢; exact ⟨cfT_wfix b h.1, cfB_wfix bs h.2⟩
theorem cfF_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.cfF L bs) = true
  | [], _ => rfl
  | (_, .lambda _ e) :: bs, h => by
    simp only [G0.wfixB, G0.wfix, PG.cfF, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_wfix e h.1, cfF_wfix bs h.2⟩
  | (_, .box) :: bs, h | (_, .bvar _) :: bs, h | (_, .fvar _) :: bs, h | (_, .prim _) :: bs, h
  | (_, .const _) :: bs, h | (_, .letIn _ _ _) :: bs, h | (_, .app _ _) :: bs, h
  | (_, .construct _ _ _) :: bs, h | (_, .case _ _ _) :: bs, h | (_, .proj _ _) :: bs, h
  | (_, .fix _ _) :: bs, h => by
    simp only [G0.wfixB, PG.cfF, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_wfix _ h.1, cfF_wfix bs h.2⟩
theorem cfD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (PG.cfD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.cfD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, cfT_wfix b h.1.2⟩, cfD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (cfT_lamsAtLeast r b h0)
end

theorem cfT_const {f : LBTerm} (hf : ∀ c, f ≠ .const c) : ∀ c, PG.cfT L f ≠ .const c := by
  intro c e
  cases f with
  | const c' => exact hf c' rfl
  | case ip d bs => simp only [PG.cfT] at e; split at e <;> cases e
  | _ => simp [PG.cfT] at e

mutual
theorem cfT_satU : ∀ t : LBTerm, satU t = true → satU (PG.cfT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.cfT] at h ⊢; exact cfT_satU b h
  | .letIn _ b c, h => by
    simp only [satU, PG.cfT, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satU b h.1, cfT_satU c h.2⟩
  | .app f a, h => by
    simp only [satU, PG.cfT, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satHU f h.1, cfT_satU a h.2⟩
  | .construct _ _ as, h => by simp only [satU, PG.cfT] at h ⊢; exact cfL_satU as h
  | .case ip d bs, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.cfT]
    split
    · simp only [satU, Bool.and_eq_true]
      exact ⟨by rw [satU_lbLift]; exact cfT_satU d h.1, cfF_satU bs h.2⟩
    · simp only [satU, Bool.and_eq_true]; exact ⟨cfT_satU d h.1, cfB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.cfT] at h ⊢; exact cfT_satU d h
  | .fix ds _, h => by simp only [satU, PG.cfT] at h ⊢; exact cfD_satU ds h
theorem cfT_satHU : ∀ t : LBTerm, satHU t = true → satHU (PG.cfT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.cfT] at h ⊢; exact cfT_satU b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.cfT, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satU b h.1, cfT_satU c h.2⟩
  | .app f a, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      simp only [satHU, Bool.and_eq_true] at h'
      have e : PG.cfT L (.app f a) = .app (.const c) (PG.cfT L a) := by
        rw [hfc]; simp only [PG.cfT]
      rw [e]
      simp only [satHU, Bool.and_eq_true]
      exact ⟨h'.1, cfT_satU a h'.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [PG.cfT]
      exact satHU_app (cfT_satHU f h.1) (cfT_satU a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.cfT] at h ⊢; exact cfL_satU as h
  | .case ip d bs, h => by
    have := cfT_satU (.case ip d bs) h
    exact satHU_of_satU _ this
  | .proj _ d, h => by simp only [satHU, PG.cfT] at h ⊢; exact cfT_satU d h
  | .fix ds _, h => by simp only [satHU, PG.cfT] at h ⊢; exact cfD_satU ds h
theorem cfL_satU : ∀ as : List LBTerm, satUL as = true → satUL (PG.cfL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.cfL, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satU a h.1, cfL_satU as h.2⟩
theorem cfB_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.cfB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.cfB, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satU b h.1, cfB_satU bs h.2⟩
theorem cfF_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.cfF L bs) = true
  | [], _ => rfl
  | (_, .lambda _ e) :: bs, h => by
    simp only [satUB, satU, PG.cfF, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_satU e h.1, cfF_satU bs h.2⟩
  | (_, .box) :: bs, h | (_, .bvar _) :: bs, h | (_, .fvar _) :: bs, h | (_, .prim _) :: bs, h
  | (_, .const _) :: bs, h | (_, .letIn _ _ _) :: bs, h | (_, .app _ _) :: bs, h
  | (_, .construct _ _ _) :: bs, h | (_, .case _ _ _) :: bs, h | (_, .proj _ _) :: bs, h
  | (_, .fix _ _) :: bs, h => by
    simp only [satUB, PG.cfF, Bool.and_eq_true] at h ⊢
    exact ⟨cfT_satU _ h.1, cfF_satU bs h.2⟩
theorem cfD_satU : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.cfD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.cfD, Bool.and_eq_true] at h ⊢; exact ⟨cfT_satU b h.1, cfD_satU ds h.2⟩
end

end

/-! ## M4 -/

/-- **M4 preserves `WfLB`.** -/
theorem wfLB_cfProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.cfProg p) := by
  have e : PG.cfProg p = (PG.mapBodies (PG.cfT p.1) p.1 ++ [], PG.cfT p.1 p.2) := by
    simp [PG.cfProg]
  rw [e]
  exact wfLB_map h (fun b hb => cfT_closedn b 0 hb) cfT_wfix cfT_satU cfT_noLimbs

/-- **M4** (`M4_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m4 : M4_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_cfProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_cfProg hp) (mapBodies_envS hL fun b hb => cfT_pss b hb)
      (cfT_pss p.2 hnl.1) hv

end Middle.LBoxWf
