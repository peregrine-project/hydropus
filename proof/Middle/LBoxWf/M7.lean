import Middle.LBoxWf.M6

/-!
# M7, identity cases (`cidProg`): `WfLB` and the simulation

`cidT L` replaces a `case` whose branches rebuild the scrutinee's constructor (`cidOk`) by the
scrutinee. The result is a subterm of the input, so guardedness and saturation are kept
(`cidT_wf`). The simulation is `psStage_sim` (rule `caseId` of `PSS`).

Counterpart: Peregrine's identity-case removal; none in CertiRocq.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

section
variable {L : GlobalDeclarations}

theorem cidT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.cidT L t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.cidT] at h ⊢; exact cidT_lamsAtLeast r b h

mutual
theorem cidT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.cidT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.cidT] at h ⊢; exact cidT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.cidT, Bool.and_eq_true] at h ⊢; exact ⟨cidT_wfix b h.1, cidT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, PG.cidT, Bool.and_eq_true] at h ⊢; exact ⟨cidT_wfix f h.1, cidT_wfix a h.2⟩
  | .construct _ _ as, h => by simp only [G0.wfix, PG.cidT] at h ⊢; exact cidL_wfix as h
  | .case ip d bs, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [PG.cidT]
    split
    · exact cidT_wfix d h.1
    · simp only [G0.wfix, Bool.and_eq_true]; exact ⟨cidT_wfix d h.1, cidB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.cidT] at h ⊢; exact cidT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.cidT] at h ⊢; exact cidD_wfix ds h
theorem cidL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.cidL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.cidL, Bool.and_eq_true] at h ⊢; exact ⟨cidT_wfix a h.1, cidL_wfix as h.2⟩
theorem cidB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.cidB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.cidB, Bool.and_eq_true] at h ⊢; exact ⟨cidT_wfix b h.1, cidB_wfix bs h.2⟩
theorem cidD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (PG.cidD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.cidD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, cidT_wfix b h.1.2⟩, cidD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (cidT_lamsAtLeast r b h0)
end

mutual
theorem cidT_satU : ∀ t : LBTerm, satU t = true → satU (PG.cidT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.cidT] at h ⊢; exact cidT_satU b h
  | .letIn _ b c, h => by
    simp only [satU, PG.cidT, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satU b h.1, cidT_satU c h.2⟩
  | .app f a, h => by
    simp only [satU, PG.cidT, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satHU f h.1, cidT_satU a h.2⟩
  | .construct _ _ as, h => by simp only [satU, PG.cidT] at h ⊢; exact cidL_satU as h
  | .case ip d bs, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.cidT]
    split
    · exact cidT_satU d h.1
    · simp only [satU, Bool.and_eq_true]; exact ⟨cidT_satU d h.1, cidB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.cidT] at h ⊢; exact cidT_satU d h
  | .fix ds _, h => by simp only [satU, PG.cidT] at h ⊢; exact cidD_satU ds h
theorem cidT_satHU : ∀ t : LBTerm, satHU t = true → satHU (PG.cidT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.cidT] at h ⊢; exact cidT_satU b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.cidT, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satU b h.1, cidT_satU c h.2⟩
  | .app f a, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      simp only [satHU, Bool.and_eq_true] at h'
      have e : PG.cidT L (.app f a) = .app (.const c) (PG.cidT L a) := by
        rw [hfc]; simp only [PG.cidT]
      rw [e]
      simp only [satHU, Bool.and_eq_true]
      exact ⟨h'.1, cidT_satU a h'.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [PG.cidT]
      exact satHU_app (cidT_satHU f h.1) (cidT_satU a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.cidT] at h ⊢; exact cidL_satU as h
  | .case ip d bs, h => by
    have := cidT_satU (.case ip d bs) h
    exact satHU_of_satU _ this
  | .proj _ d, h => by simp only [satHU, PG.cidT] at h ⊢; exact cidT_satU d h
  | .fix ds _, h => by simp only [satHU, PG.cidT] at h ⊢; exact cidD_satU ds h
theorem cidL_satU : ∀ as : List LBTerm, satUL as = true → satUL (PG.cidL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.cidL, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satU a h.1, cidL_satU as h.2⟩
theorem cidB_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.cidB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.cidB, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satU b h.1, cidB_satU bs h.2⟩
theorem cidD_satU : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.cidD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.cidD, Bool.and_eq_true] at h ⊢; exact ⟨cidT_satU b h.1, cidD_satU ds h.2⟩
end

end

/-! ## M7 -/

/-- **M7 preserves `WfLB`.** -/
theorem wfLB_cidProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.cidProg p) := by
  have e : PG.cidProg p = (PG.mapBodies (PG.cidT p.1) p.1 ++ [], PG.cidT p.1 p.2) := by
    simp only [PG.cidProg, List.append_nil, PG.mapBodies]
    exact Prod.ext (List.map_congr_left fun d _ => cidDecl_eq p.1 d) rfl
  rw [e]
  exact wfLB_map h (fun b hb => cidT_closedn b 0 hb) cidT_wfix cidT_satU cidT_noLimbs

/-- **M7** (`M7_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m7 : M7_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_cidProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_cidProg hp) (cidProg_envS hL) (cidT_pss p.2 hnl.1) hv

end Middle.LBoxWf
