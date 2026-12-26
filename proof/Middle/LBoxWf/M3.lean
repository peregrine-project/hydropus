import Middle.LBoxWf.M2

/-!
# M3, applied lets (`alProg`), and the common part of the `PSS` stages

The outputs of the passes M3–M8 are related to their inputs by the relation `PSS`. `PSS` has
semantic rules (`cseVal`, `lamCase`), so guardedness and saturation are shown for each
rewrite function, not for `PSS`. The simulation of every `PSS` stage is `ps_evalS` at an arbitrary value (`psStage_sim`),
with the identity on encodings (`PSS.decS_eq`).

M3: `alT` floats an applied `let` and pushes an atomic argument into the branches of an applied
`case` (`floatApp`); both keep `G0.wfix` and `satU` (`floatApp_wf`).

Counterpart: Peregrine's applied-let floating; the administrative let/case commutations of
CertiRocq's `LambdaBoxLocal` (none proved there; correctness in `PSS`, rules `appLet`,
`appCase`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## The simulation of a `PSS` stage -/

/-- **A `PSS` stage simulates every strict evaluation of a well-formed input**, to a value
related by `PSS`, equal on encodings. -/
theorem psStage_sim {p q : GlobalDeclarations × LBTerm} {w : LBTerm} (h : WfLB p) (h' : WfLB q)
    (hE : PEnvS p.1 q.1) (hr : PSS RNatS p.1 q.1 p.2 q.2)
    (hv : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags q.1 q.2 w' ∧ ∀ n, w = enc n → w' = enc n := by
  obtain ⟨v', ev, sv, -⟩ := ps_evalS h.bodies h'.bodies hE h'.rgood hv h.closed hr h'.closed
  refine ⟨v', ev, fun n hn => ?_⟩
  subst hn
  exact PSS.decS_eq sv (decS_enc n)

/-! ## Pushing an argument into the branches -/

theorem satUB_pushB {a : LBTerm} (ha : satU a = true) :
    ∀ bs : List (List BinderName × LBTerm), satUB bs = true → satUB (PG.pushB a bs) = true
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [satUB, PG.pushB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, satUB_pushB ha bs h.2⟩
    simp only [satU, Bool.and_eq_true]
    exact ⟨satHU_of_satU _ h.1, by rw [satU_lbLift]; exact ha⟩

theorem wfixB_pushB {a : LBTerm} (ha : G0.wfix a = true) :
    ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true → G0.wfixB (PG.pushB a bs) = true
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [G0.wfixB, PG.pushB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wfixB_pushB ha bs h.2⟩
    simp only [G0.wfix, Bool.and_eq_true]
    exact ⟨h.1, by rw [wfix0_lbLift]; exact ha⟩

/-! ## `floatApp` -/

theorem satU_floatApp {f a : LBTerm} (hf : satHU f = true) (ha : satU a = true) :
    satU (PG.floatApp f a) = true := by
  unfold PG.floatApp
  split
  · rename_i na b g
    simp only [satHU, Bool.and_eq_true] at hf
    simp only [satU, Bool.and_eq_true]
    exact ⟨hf.1, satHU_of_satU _ hf.2, by rw [satU_lbLift]; exact ha⟩
  · split
    · simp only [satHU, Bool.and_eq_true] at hf
      simp only [satU, Bool.and_eq_true]
      exact ⟨hf.1, satUB_pushB ha _ hf.2⟩
    · simp only [satU, Bool.and_eq_true]; exact ⟨hf, ha⟩
  · simp only [satU, Bool.and_eq_true]; exact ⟨hf, ha⟩

theorem satHU_floatApp {f a : LBTerm} (hf : satHU f = true) (ha : satU a = true) :
    satHU (PG.floatApp f a) = true := by
  unfold PG.floatApp
  split
  · rename_i na b g
    simp only [satHU, Bool.and_eq_true] at hf
    simp only [satHU, satU, Bool.and_eq_true]
    exact ⟨hf.1, satHU_of_satU _ hf.2, by rw [satU_lbLift]; exact ha⟩
  · split
    · simp only [satHU, Bool.and_eq_true] at hf
      simp only [satHU, Bool.and_eq_true]
      exact ⟨hf.1, satUB_pushB ha _ hf.2⟩
    · exact satHU_app hf ha
  · exact satHU_app hf ha

theorem wfix_floatApp {f a : LBTerm} (hf : G0.wfix f = true) (ha : G0.wfix a = true) :
    G0.wfix (PG.floatApp f a) = true := by
  unfold PG.floatApp
  split
  · simp only [G0.wfix, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, hf.2, by rw [wfix0_lbLift]; exact ha⟩
  · split
    · simp only [G0.wfix, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, wfixB_pushB ha _ hf.2⟩
    · rw [show G0.wfix (.app _ a) = (G0.wfix _ && G0.wfix a) from rfl, hf, ha]; rfl
  · rw [show G0.wfix (.app _ a) = (G0.wfix _ && G0.wfix a) from rfl, hf, ha]; rfl

/-! ## `alT` -/

theorem alT_const {f : LBTerm} (hf : ∀ c, f ≠ .const c) : ∀ c, PG.alT f ≠ .const c := by
  intro c e
  cases f with
  | const c' => exact hf c' rfl
  | app g a =>
    simp only [PG.alT, PG.floatApp] at e
    split at e
    · cases e
    · split at e <;> cases e
    · cases e
  | _ => simp [PG.alT] at e

theorem alT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.alT t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.alT] at h ⊢; exact alT_lamsAtLeast r b h

mutual
theorem alT_wfix : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.alT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [G0.wfix, PG.alT] at h ⊢; exact alT_wfix b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_wfix b h.1, alT_wfix c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, PG.alT, Bool.and_eq_true] at h ⊢
    exact wfix_floatApp (alT_wfix f h.1) (alT_wfix a h.2)
  | .construct _ _ as, h => by simp only [G0.wfix, PG.alT] at h ⊢; exact alL_wfix as h
  | .case _ d bs, h => by
    simp only [G0.wfix, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_wfix d h.1, alB_wfix bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.alT] at h ⊢; exact alT_wfix d h
  | .fix ds _, h => by simp only [G0.wfix, PG.alT] at h ⊢; exact alD_wfix ds h
theorem alL_wfix : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.alL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.alL, Bool.and_eq_true] at h ⊢; exact ⟨alT_wfix a h.1, alL_wfix as h.2⟩
theorem alB_wfix : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.alB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.alB, Bool.and_eq_true] at h ⊢; exact ⟨alT_wfix b h.1, alB_wfix bs h.2⟩
theorem alD_wfix : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (PG.alD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.alD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, alT_wfix b h.1.2⟩, alD_wfix ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (alT_lamsAtLeast r b h0)
end

mutual
theorem alT_satU : ∀ t : LBTerm, satU t = true → satU (PG.alT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satU, PG.alT] at h ⊢; exact alT_satU b h
  | .letIn _ b c, h => by
    simp only [satU, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU b h.1, alT_satU c h.2⟩
  | .app f a, h => by
    simp only [satU, Bool.and_eq_true] at h
    simp only [PG.alT]
    exact satU_floatApp (alT_satHU f h.1) (alT_satU a h.2)
  | .construct _ _ as, h => by simp only [satU, PG.alT] at h ⊢; exact alL_satU as h
  | .case _ d bs, h => by
    simp only [satU, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU d h.1, alB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.alT] at h ⊢; exact alT_satU d h
  | .fix ds _, h => by simp only [satU, PG.alT] at h ⊢; exact alD_satU ds h
theorem alT_satHU : ∀ t : LBTerm, satHU t = true → satHU (PG.alT t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h | .const _, h => h
  | .lambda _ b, h => by simp only [satHU, PG.alT] at h ⊢; exact alT_satU b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU b h.1, alT_satU c h.2⟩
  | .app f a, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      simp only [satHU, Bool.and_eq_true] at h'
      have e : PG.alT (.app f a) = .app (.const c) (PG.alT a) := by
        rw [hfc]; simp only [PG.alT, PG.floatApp]
      rw [e]
      simp only [satHU, Bool.and_eq_true]
      exact ⟨h'.1, alT_satU a h'.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [PG.alT]
      exact satHU_floatApp (alT_satHU f h.1) (alT_satU a h.2)
  | .construct _ _ as, h => by simp only [satHU, PG.alT] at h ⊢; exact alL_satU as h
  | .case _ d bs, h => by
    simp only [satHU, PG.alT, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU d h.1, alB_satU bs h.2⟩
  | .proj _ d, h => by simp only [satHU, PG.alT] at h ⊢; exact alT_satU d h
  | .fix ds _, h => by simp only [satHU, PG.alT] at h ⊢; exact alD_satU ds h
theorem alL_satU : ∀ as : List LBTerm, satUL as = true → satUL (PG.alL as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.alL, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU a h.1, alL_satU as h.2⟩
theorem alB_satU : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.alB bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.alB, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU b h.1, alB_satU bs h.2⟩
theorem alD_satU : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.alD ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.alD, Bool.and_eq_true] at h ⊢; exact ⟨alT_satU b h.1, alD_satU ds h.2⟩
end

/-! ## M3 -/

/-- `WfLB` of a pass that rewrites the bodies and the main term by `g`, from the properties of `g`
on the terms of a well-formed program. -/
theorem wfLB_map {L : GlobalDeclarations} {t : LBTerm} {g : LBTerm → LBTerm} (h : WfLB (L, t))
    (hc : ∀ b, closedn 0 b = true → closedn 0 (g b) = true)
    (hw : ∀ b, G0.wfix b = true → G0.wfix (g b) = true)
    (hs : ∀ b, satU b = true → satU (g b) = true)
    (hn : ∀ b, noLimbs b = true → noLimbs (g b) = true) :
    WfLB (PG.mapBodies g L ++ [], g t) := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have hnP : noLimbsProg (PG.mapBodies g L ++ [], g t) = true := by
    simp only [noLimbsProg, Bool.and_eq_true]
    exact ⟨hn t hnl.1, envNoLimbsB_mapApp hnl.2 hn rfl⟩
  refine wfLB_mapApp h (fun kn cb b hl hb => ⟨hc b (h.bodies kn cb b hl hb),
    hw b (h.lenvWfix kn cb b hl hb), satT_of_satU _ (hs b (satU_of_satT b (h.satL kn cb b hl hb)))
      (hn b (hE kn cb b hl hb))⟩) NewOK.nil (hc t h.closed) (hw t h.wfix)
    (satT_of_satU _ (hs t (satU_of_satT t h.sat)) (hn t hnl.1)) hnP

/-- **M3 preserves `WfLB`.** -/
theorem wfLB_alProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.alProg p) := by
  have e : PG.alProg p = (PG.mapBodies PG.alT p.1 ++ [], PG.alT p.2) := by
    simp [PG.alProg]
  rw [e]
  exact wfLB_map h (fun b hb => alT_closedn b 0 hb) alT_wfix alT_satU alT_noLimbs

/-- **M3** (`M3_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m3 : M3_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_alProg hp
  · cases hq
    have hnl := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hnl
    have hL := envNoLimbs_of_B hnl.2
    exact psStage_sim hp (wfLB_alProg hp) (mapBodies_envS hL fun b hb => alT_pss b hb)
      (alT_pss p.2 hnl.1) hv

end Middle.LBoxWf
