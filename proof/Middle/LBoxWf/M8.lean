import Middle.LBoxWf.M7

/-!
# M8, constant lifting (`liftProg`): `WfLB` and the simulation

`liftT` replaces a closed constructor tree (`CT`, at least two constructors) by a fresh constant
`liftName i` whose body is the tree (`newDecls`). A constant is guarded and saturated in every
position and the lifted names are not realised operations (`natOpOf_liftName`: their module path
is `PGLift`); a constructor tree is closed, guarded and saturated (`ct_wfix`, `ct_satU`). The
simulation is `psStage_sim` (rule `lift` of `PSS`).

Counterpart: Peregrine's `ELiftConstants`; none in CertiRocq.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## Names that are not realised operations -/

/-- The last component of a module path. -/
def mpLast : ModPath → String
  | .MPdot _ s => s
  | .MPfile _ => ""

theorem natOps_mp_ne_PGLift :
    (natOps.all fun op => mpLast (toKername op.name).mp != "PGLift") = true := by
  decide

theorem natOpOf_liftName (i : Nat) : natOpOf (PG.liftName i) = none := by
  unfold natOpOf
  rw [List.find?_eq_none]
  intro op hop hb
  have e := LcnfProof.PassB.N.Kername.eq_of_beq' _ _ hb
  have := List.all_eq_true.mp natOps_mp_ne_PGLift op hop
  rw [e] at this
  simp [PG.liftName, mpLast] at this

theorem mkTable_snd {vs : List LBTerm} {v : LBTerm} {k : Kername} (h : (v, k) ∈ PG.mkTable vs) :
    v ∈ vs ∧ ∃ i, k = PG.liftName i := by
  unfold PG.mkTable at h
  rw [List.mem_map] at h
  obtain ⟨⟨i, v'⟩, hz, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨(List.of_mem_zip hz).2, i, rfl⟩

/-! ## Constructor trees -/

theorem ct_wfix : ∀ {t : LBTerm}, PG.CT t = true → G0.wfix t = true
  | .construct _ _ List.nil, _ => rfl
  | .app f a, h => by
    simp only [PG.CT, Bool.and_eq_true] at h
    simp only [G0.wfix, Bool.and_eq_true]; exact ⟨ct_wfix h.1, ct_wfix h.2⟩

theorem ct_satU : ∀ {t : LBTerm}, PG.CT t = true → satU t = true ∧ satHU t = true
  | .construct _ _ List.nil, _ => ⟨rfl, rfl⟩
  | .app f a, h => by
    simp only [PG.CT, Bool.and_eq_true] at h
    have h1 := ct_satU h.1
    have h2 := ct_satU h.2
    have hf : ∀ c, f ≠ .const c := fun c e => by rw [e] at h; simp [PG.CT] at h
    refine ⟨?_, ?_⟩
    · simp only [satU, Bool.and_eq_true]; exact ⟨h1.2, h2.1⟩
    · rw [satHU_app_ne hf, Bool.and_eq_true]; exact ⟨h1.2, h2.1⟩

/-! ## `liftT` -/

section
variable {L N : GlobalDeclarations} {tbl : List (LBTerm × Kername)}

theorem liftRef_op (htb : ∀ e ∈ tbl, natOpOf e.2 = none) {t : LBTerm} {g : Kername}
    (h : PG.liftRef L N tbl t = some g) : natOpOf g = none := by
  unfold PG.liftRef at h
  split at h
  · split at h
    · rename_i e
      split at h
      · cases h
        have : ∀ r : List (LBTerm × Kername), (∀ e ∈ r, natOpOf e.2 = none) →
            PG.findName t r = some g → natOpOf g = none := by
          intro r
          induction r with
          | nil => intro _ h; cases h
          | cons x r ih =>
            intro hr h
            simp only [PG.findName] at h
            split at h
            · cases h; exact hr x (List.mem_cons_self ..)
            · exact ih (fun e he => hr e (List.mem_cons_of_mem _ he)) h
        exact this tbl htb e
      · cases h
    · cases h
  · cases h

theorem liftRef_const {c : Kername} {a : LBTerm} : PG.liftRef L N tbl (.app (.const c) a) = none := by
  simp [PG.liftRef, PG.liftable, PG.CT]

theorem liftT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.liftT L N tbl t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.liftT] at h ⊢; exact liftT_lamsAtLeast r b h

mutual
theorem liftT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.liftT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.liftT] at h ⊢; exact liftT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_wfix b h.1, liftT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h
    simp only [PG.liftT]
    split
    · rfl
    · simp only [G0.wfix, Bool.and_eq_true]; exact ⟨liftT_wfix f h.1, liftT_wfix a h.2⟩
  | .construct _ _ as, h => by simp only [G0.wfix, PG.liftT] at h ⊢; exact liftL_wfix as h
  | .case _ d bs, h => by
    simp only [G0.wfix, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_wfix d h.1, liftB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.liftT] at h ⊢; exact liftT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.liftT] at h ⊢; exact liftD_wfix ds h
theorem liftL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.liftL L N tbl as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.liftL, Bool.and_eq_true] at h ⊢; exact ⟨liftT_wfix a h.1, liftL_wfix as h.2⟩
theorem liftB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.liftB L N tbl bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.liftB, Bool.and_eq_true] at h ⊢; exact ⟨liftT_wfix b h.1, liftB_wfix bs h.2⟩
theorem liftD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true →
    G0.wfixD (PG.liftD L N tbl ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.liftD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, liftT_wfix b h.1.2⟩, liftD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (liftT_lamsAtLeast r b h0)
end

mutual
theorem liftT_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ t : LBTerm, satU t = true → satU (PG.liftT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.liftT] at h ⊢; exact liftT_satU htb b h
  | .letIn _ b c, h => by
    simp only [satU, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb b h.1, liftT_satU htb c h.2⟩
  | .app f a, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.liftT]
    split
    · rename_i g e
      simp [satU, liftRef_op htb e]
    · simp only [satU, Bool.and_eq_true]; exact ⟨liftT_satHU htb f h.1, liftT_satU htb a h.2⟩
  | .construct _ _ as, h => by simp only [satU, PG.liftT] at h ⊢; exact liftL_satU htb as h
  | .case _ d bs, h => by
    simp only [satU, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb d h.1, liftB_satU htb bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.liftT] at h ⊢; exact liftT_satU htb d h
  | .fix ds _, h => by simp only [satU, PG.liftT] at h ⊢; exact liftD_satU htb ds h
theorem liftT_satHU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ t : LBTerm, satHU t = true → satHU (PG.liftT L N tbl t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.liftT] at h ⊢; exact liftT_satU htb b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb b h.1, liftT_satU htb c h.2⟩
  | .app f a, h => by
    simp only [PG.liftT]
    split
    · rename_i g e
      simp [satHU, liftRef_op htb e]
    · by_cases hc : ∃ c, f = .const c
      · obtain ⟨c, hfc⟩ := hc
        have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
        simp only [satHU, Bool.and_eq_true] at h'
        have e : PG.liftT L N tbl f = .const c := by rw [hfc]; rfl
        rw [e]
        simp only [satHU, Bool.and_eq_true]
        exact ⟨h'.1, liftT_satU htb a h'.2⟩
      · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
        rw [satHU_app_ne hf', Bool.and_eq_true] at h
        exact satHU_app (liftT_satHU htb f h.1) (liftT_satU htb a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.liftT] at h ⊢; exact liftL_satU htb as h
  | .case _ d bs, h => by
    simp only [satHU, PG.liftT, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb d h.1, liftB_satU htb bs h.2⟩
  | .proj _ d, h => by simp only [satHU, PG.liftT] at h ⊢; exact liftT_satU htb d h
  | .fix ds _, h => by simp only [satHU, PG.liftT] at h ⊢; exact liftD_satU htb ds h
theorem liftL_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ as : List LBTerm, satUL as = true → satUL (PG.liftL L N tbl as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.liftL, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb a h.1, liftL_satU htb as h.2⟩
theorem liftB_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ bs : List (List BinderName × LBTerm), satUB bs = true → satUB (PG.liftB L N tbl bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.liftB, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb b h.1, liftB_satU htb bs h.2⟩
theorem liftD_satU (htb : ∀ e ∈ tbl, natOpOf e.2 = none) :
    ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.liftD L N tbl ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.liftD, Bool.and_eq_true] at h ⊢; exact ⟨liftT_satU htb b h.1, liftD_satU htb ds h.2⟩
end

end

/-! ## The appended constants -/

theorem newOK_newDecls (vs : List LBTerm) (hv : ∀ v ∈ vs, PG.CT v = true) :
    NewOK (PG.newDecls (PG.mkTable vs)) := by
  intro e he
  unfold PG.newDecls at he
  rw [List.mem_map] at he
  obtain ⟨⟨v, k⟩, hm, rfl⟩ := he
  obtain ⟨hvm, i, rfl⟩ := mkTable_snd hm
  have hct := hv v hvm
  exact ⟨v, rfl, PG.CT.closedn hct 0, ct_wfix hct,
    satT_of_satU _ (ct_satU hct).1 (ct_noLimbs hct), natOpOf_liftName i⟩

theorem mkTable_ops (vs : List LBTerm) : ∀ e ∈ PG.mkTable vs, natOpOf e.2 = none := by
  intro e he
  obtain ⟨v, k⟩ := e
  obtain ⟨-, i, rfl⟩ := mkTable_snd he
  exact natOpOf_liftName i

/-! ## M8 -/

/-- **M8 preserves `WfLB`.** -/
theorem wfLB_liftProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.liftProg p) := by
  obtain ⟨L, t⟩ := p
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have hct := collectProg_ct (L, t)
  have htb := mkTable_ops (PG.collectProg (L, t))
  have e : PG.liftProg (L, t) = (PG.mapBodies (PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t))))
      (PG.mkTable (PG.collectProg (L, t)))) L ++ PG.newDecls (PG.mkTable (PG.collectProg (L, t))),
      PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t)))) (PG.mkTable (PG.collectProg (L, t))) t) := by
    simp only [PG.liftProg, PG.mapBodies]
    exact Prod.ext (by congr 1) rfl
  rw [e]
  have hT : ∀ b, closedn 0 b = true → G0.wfix b = true → satT b = true → noLimbs b = true →
      closedn 0 (PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t))))
        (PG.mkTable (PG.collectProg (L, t))) b) = true ∧
      G0.wfix (PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t))))
        (PG.mkTable (PG.collectProg (L, t))) b) = true ∧
      satT (PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t))))
        (PG.mkTable (PG.collectProg (L, t))) b) = true :=
    fun b h1 h2 h3 h4 => ⟨liftT_closedn b 0 h1, liftT_wfix b h2,
      satT_of_satU _ (liftT_satU htb b (satU_of_satT b h3)) (liftT_noLimbs b h4)⟩
  have hn : noLimbsProg (PG.mapBodies (PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t))))
      (PG.mkTable (PG.collectProg (L, t)))) L ++ PG.newDecls (PG.mkTable (PG.collectProg (L, t))),
      PG.liftT L (PG.newDecls (PG.mkTable (PG.collectProg (L, t)))) (PG.mkTable (PG.collectProg (L, t))) t)
      = true := by
    simp only [noLimbsProg, Bool.and_eq_true]
    refine ⟨liftT_noLimbs t hnl.1, envNoLimbsB_mapApp hnl.2 (fun b hb => liftT_noLimbs b hb) ?_⟩
    rw [envNoLimbsB_eq]
    exact allBodies_newDecls fun v hv => ct_noLimbs (hct v hv)
  obtain ⟨c1, c2, c3⟩ := hT t h.closed h.wfix h.sat hnl.1
  exact wfLB_mapApp h (fun kn cb b hl hb => hT b (h.bodies kn cb b hl hb) (h.lenvWfix kn cb b hl hb)
    (h.satL kn cb b hl hb) (hE kn cb b hl hb)) (newOK_newDecls _ hct) c1 c2 c3 hn

/-- **M8** (`M8_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m8 : M8_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_liftProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_liftProg hp) (liftProg_envS hL) (liftT_pss p.2 hnl.1) hv

end Middle.LBoxWf
