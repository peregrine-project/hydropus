import Middle.LBoxWf.M5

/-!
# M6, dead arguments of constants (`deargProg`): `WfLB` and the simulation

`deT` replaces `f a`, for a constant `f := λ x. b` with `x` dead, by a fresh constant
`g = deargName f` whose body `csubst □ 0 b` is appended (`deargNew`). A constant in every position
is guarded, and `g` is not a realised operation (`natOpOf_deargName`), so `deT` keeps guardedness
and saturation; the appended bodies are closed, guarded and saturated because the bodies of the
input are (`newOK_deargNew`). The simulation is `psStage_sim` (rule `deargC` of `PSS`).

Counterpart: MetaRocq's `dearg_consts` (`MR E/EDeargs` in the extraction plugin
`ConCert/Extraction/Dearg*`), with MetaRocq's `wellformed` as pre- and postcondition.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## Names that are not realised operations -/

theorem natOpOf_none_of_id {c : Kername} (h : (natOps.all fun op => (toKername op.name).id != c.id) = true) :
    natOpOf c = none := by
  unfold natOpOf
  rw [List.find?_eq_none]
  intro op hop hb
  have e := LcnfProof.PassB.N.Kername.eq_of_beq' _ _ hb
  have := List.all_eq_true.mp h op hop
  rw [e] at this
  simp at this

theorem natOps_id_ne_PGdearg : (natOps.all fun op => (toKername op.name).id != "PGdearg") = true := by
  decide

theorem natOpOf_deargName (f : Kername) : natOpOf (PG.deargName f) = none :=
  natOpOf_none_of_id natOps_id_ne_PGdearg

theorem deargTable_snd {L : GlobalDeclarations} {f g : Kername} (h : (f, g) ∈ PG.deargTable L) :
    g = PG.deargName f := by
  unfold PG.deargTable at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨f', d⟩, -, hd⟩ := h
  simp only at hd
  split at hd
  · split at hd
    · cases hd; rfl
    · cases hd
  · cases hd

/-! ## `deT` -/

section
variable {L N : GlobalDeclarations} {tbl : List (Kername × Kername)}

theorem deargRef_op (htb : ∀ e ∈ tbl, natOpOf e.2 = none) {t : LBTerm} {g : Kername}
    (h : PG.deargRef L N tbl t = some g) : natOpOf g = none := by
  unfold PG.deargRef at h
  split at h
  · split at h
    · rename_i e
      split at h
      · cases h; exact htb _ (List.mem_of_find?_eq_some e)
      · cases h
    · cases h
  · cases h

theorem deT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.deT L N tbl t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.deT] at h ⊢; exact deT_lamsAtLeast r b h

mutual
theorem deT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.deT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.deT] at h ⊢; exact deT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_wfix b h.1, deT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [PG.deT]
    split
    · rfl
    · simp only [G0.wfix, Bool.and_eq_true]; exact ⟨deT_wfix f h.1, deT_wfix a h.2⟩
  | .construct _ _ as, h => by simp only [G0.wfix, PG.deT] at h ⊢; exact deL_wfix as h
  | .case _ d bs, h => by
    simp only [G0.wfix, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_wfix d h.1, deB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.deT] at h ⊢; exact deT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.deT] at h ⊢; exact deD_wfix ds h
theorem deL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.deL L N tbl as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.deL, Bool.and_eq_true] at h ⊢; exact ⟨deT_wfix a h.1, deL_wfix as h.2⟩
theorem deB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.deB L N tbl bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.deB, Bool.and_eq_true] at h ⊢; exact ⟨deT_wfix b h.1, deB_wfix bs h.2⟩
theorem deD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true →
    G0.wfixD (PG.deD L N tbl ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.deD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, deT_wfix b h.1.2⟩, deD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (deT_lamsAtLeast r b h0)
end

mutual
theorem deT_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ t : LBTerm, satU t = true → satU (PG.deT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.deT] at h ⊢; exact deT_satU htb b h
  | .letIn _ b c, h => by
    simp only [satU, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb b h.1, deT_satU htb c h.2⟩
  | .app f a, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.deT]
    split
    · rename_i g e
      simp [satU, deargRef_op htb e]
    · simp only [satU, Bool.and_eq_true]; exact ⟨deT_satHU htb f h.1, deT_satU htb a h.2⟩
  | .construct _ _ as, h => by simp only [satU, PG.deT] at h ⊢; exact deL_satU htb as h
  | .case _ d bs, h => by
    simp only [satU, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb d h.1, deB_satU htb bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.deT] at h ⊢; exact deT_satU htb d h
  | .fix ds _, h => by simp only [satU, PG.deT] at h ⊢; exact deD_satU htb ds h
theorem deT_satHU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ t : LBTerm, satHU t = true → satHU (PG.deT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.deT] at h ⊢; exact deT_satU htb b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb b h.1, deT_satU htb c h.2⟩
  | .app f a, h => by
    simp only [PG.deT]
    split
    · rename_i g e
      simp [satHU, deargRef_op htb e]
    · by_cases hc : ∃ c, f = .const c
      · obtain ⟨c, hfc⟩ := hc
        have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
        simp only [satHU, Bool.and_eq_true] at h'
        have e : PG.deT L N tbl f = .const c := by rw [hfc]; rfl
        rw [e]
        simp only [satHU, Bool.and_eq_true]
        exact ⟨h'.1, deT_satU htb a h'.2⟩
      · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
        rw [satHU_app_ne hf', Bool.and_eq_true] at h
        exact satHU_app (deT_satHU htb f h.1) (deT_satU htb a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.deT] at h ⊢; exact deL_satU htb as h
  | .case _ d bs, h => by
    simp only [satHU, PG.deT, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb d h.1, deB_satU htb bs h.2⟩
  | .proj _ d, h => by simp only [satHU, PG.deT] at h ⊢; exact deT_satU htb d h
  | .fix ds _, h => by simp only [satHU, PG.deT] at h ⊢; exact deD_satU htb ds h
theorem deL_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ as : List LBTerm, satUL as = true → satUL (PG.deL L N tbl as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.deL, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb a h.1, deL_satU htb as h.2⟩
theorem deB_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ bs : List (List BinderName × LBTerm), satUB bs = true → satUB (PG.deB L N tbl bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.deB, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb b h.1, deB_satU htb bs h.2⟩
theorem deD_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.deD L N tbl ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.deD, Bool.and_eq_true] at h ⊢; exact ⟨deT_satU htb b h.1, deD_satU htb ds h.2⟩
end

end

/-! ## The appended constants -/

theorem newOK_deargNew {L t} (h : WfLB (L, t)) : NewOK (PG.deargNew L (PG.deargTable L)) := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  intro e he
  unfold PG.deargNew at he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨f, g⟩, hfg, hd⟩ := he
  simp only at hd
  split at hd
  · rename_i na b hl
    cases hd
    have hc := h.bodies f _ _ hl rfl
    have hw := h.lenvWfix f _ _ hl rfl
    have hs := h.satL f _ _ hl rfl
    have hn := hE f _ _ hl rfl
    simp only [closedn] at hc
    simp only [G0.wfix] at hw
    simp only [noLimbs, Bool.and_eq_true] at hn
    have hs' : satU b = true := by
      have := satU_of_satT _ hs
      simp only [satU] at this; exact this
    refine ⟨_, rfl, closedn_csubst rfl b 0 0 hc (Nat.le_refl _), G0.wfix_csubst .box rfl 0 b hw,
      satT_of_satU _ ?_ (noLimbs_csubst rfl b 0 hn.2), ?_⟩
    · rw [← subst_closed (v := .box) rfl]; exact satU_subst rfl b 0 hs'
    · simp only; rw [deargTable_snd hfg]; exact natOpOf_deargName f
  · cases hd

theorem envNoLimbsB_deargNew {L t} (h : WfLB (L, t)) :
    envNoLimbsB (PG.deargNew L (PG.deargTable L)) = true := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  rw [envNoLimbsB_eq]
  exact allBodies_deargNew fun f na b e => by
    have := hE _ _ _ e rfl
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at this
    exact noLimbs_csubst rfl b 0 this.2

/-! ## M6 -/

/-- **M6 preserves `WfLB`.** -/
theorem wfLB_deargProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.deargProg p) := by
  obtain ⟨L, t⟩ := p
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have htb : ∀ e ∈ PG.deargTable L, natOpOf e.2 = none := fun e he => by
    obtain ⟨f, g⟩ := e
    rw [deargTable_snd he]; exact natOpOf_deargName f
  have hnT : ∀ b, noLimbs b = true →
      noLimbs (PG.deT L (PG.deargNew L (PG.deargTable L)) (PG.deargTable L) b) = true :=
    fun b hb => deT_noLimbs b hb
  have hT : ∀ b, closedn 0 b = true → G0.wfix b = true → satT b = true → noLimbs b = true →
      closedn 0 (PG.deT L (PG.deargNew L (PG.deargTable L)) (PG.deargTable L) b) = true ∧
      G0.wfix (PG.deT L (PG.deargNew L (PG.deargTable L)) (PG.deargTable L) b) = true ∧
      satT (PG.deT L (PG.deargNew L (PG.deargTable L)) (PG.deargTable L) b) = true :=
    fun b h1 h2 h3 h4 => ⟨deT_closedn b 0 h1, deT_wfix b h2,
      satT_of_satU _ (deT_satU htb b (satU_of_satT b h3)) (hnT b h4)⟩
  have hn : noLimbsProg (PG.deargProg (L, t)) = true := by
    simp only [PG.deargProg, noLimbsProg, Bool.and_eq_true]
    exact ⟨hnT t hnl.1, envNoLimbsB_mapApp hnl.2 hnT (envNoLimbsB_deargNew h)⟩
  obtain ⟨c1, c2, c3⟩ := hT t h.closed h.wfix h.sat hnl.1
  exact wfLB_mapApp h (fun kn cb b hl hb => hT b (h.bodies kn cb b hl hb) (h.lenvWfix kn cb b hl hb)
    (h.satL kn cb b hl hb) (hE kn cb b hl hb)) (newOK_deargNew h) c1 c2 c3 hn

/-- **M6** (`M6_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m6 : M6_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_deargProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_deargProg hp)
      (mapBodies_app_envS hL (fun b hb => deT_pss hL b hb) (deargNew_some _ _))
      (deT_pss hL p.2 hnl.1) hv

end Middle.LBoxWf
