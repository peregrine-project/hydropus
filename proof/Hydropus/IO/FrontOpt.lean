import Hydropus.IO.FrontLBox
import Middle.Shrink.Red.Opt

/-!
# From Lean to λpure, for observations: the optional λ□ passes

`optBox` runs after M1–M9: the local reducer and M1–M9 again (`instStep`), then types with one kept field as that field (`oneStep`), then closed fixpoints
as constants (`fcStep`). Its theorem `optBox_eval` speaks of the main term. Here is the one for observations, **`optBox_kp`**, by the relations of these
passes, which have a rule for application: `RR` for the reducer and for the removal of shadowed declarations, `OF` for the types with one field, `FC` for
the fixpoints. The second run of M1–M9 starts from a program for which only the check `frontCheckS` is known, and each of its stages keeps this check
(`Kept0`).

`OF` changes how a type is represented, so the elements of the types of data stay only because the pass leaves these types as they are
(`Middle.One.keepData`).
-/

open Lean EraseProof AsmNat
open LcnfProof LcnfProof.PassB.N
open Middle.LBoxNat
open Middle.Red
open Middle.Div (FC FTab EnvFC fc_eval rarg_fc_eq rval_fc fc_ctorApps_inv fcProg fcProg_spec)
open Pipeline Pipeline.Spec

namespace Hydropus.IO

variable {z : Prop}

/-! ## The reducer -/

theorem rr_kp {p q : LProg} (hp : inv0 p = true) (hE : EnvRR RNatS p.1 q.1) (hr : RR RNatS p.1 q.1 p.2 q.2) : Kp z z p q :=
  .of_rel (Q := RR RNatS p.1 q.1) hE.ind (fun _ _ _ _ => .app) hr (fun np d => rval_rr (rval_dat np d))
    (fun a _ h r => let ⟨v', ev, sv, _⟩ := rr_eval (inv0_bodiesClosed hp) hE h (closed_box (shut_of_inv hp).closed a) r; ⟨v', ev, sv⟩)
    (fun n _ h => rarg_rr_eq (rarg_enc (I := fun _ => false) n) h)
    fun _ _ _ _ _ h => let ⟨as', e, hl⟩ := rr_ctorApps_inv h; ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

theorem redProg_kp {p : LProg} (hp : inv0 p = true) : Kp z z p (redProg p) :=
  rr_kp hp (redEnv_rr (inv0_envNoLimbs hp)) (red_rr redEnv_axSame p.2 (shut_of_inv hp).main .nil)

theorem redIter_kp : ∀ (k : Nat) {p : LProg}, inv0 p = true → Kp z z p (redIter k p)
  | 0, _, _ => .refl _
  | k + 1, p, hp => by
    simp only [redIter]
    split
    · rename_i h'; exact (redProg_kp hp).trans (redIter_kp k h')
    · exact .refl _

theorem redRun_kp {p : LProg} : Kp z z p (redRun p) := by
  unfold redRun
  split
  · exact redIter_kp 4 ‹_›
  · exact .refl _

/-! ## M1–M9 from the check of the front -/

/-- The program `q` passes the check, and has the elements of the observations of `p`. -/
def Kept0 (z : Prop) (p q : LProg) : Prop := frontCheckS q = true ∧ Kp z z p q

theorem check_step {p q : LProg} (h : frontCheckS p = true) (s : inv0 q = true ∧ EnvSame p.1 q.1) : frontCheckS q = true := by
  have g := s.2.good (R := RNatS)
  rw [frontCheckS_eq] at h ⊢
  simp only [frontCheckR, Bool.and_eq_true] at h ⊢
  exact ⟨s.1, g.trans h.2⟩

theorem check_inv {p : LProg} (h : frontCheckS p = true) : inv0 p = true := by
  simp only [frontCheckS, Bool.and_eq_true] at h; exact h.1

/-- One more stage of M1–M9. -/
theorem Kept0.step {p q r : LProg} (h : Kept0 z p q) (s : inv0 r = true ∧ EnvSame q.1 r.1) (H : Good q → Good r → Kp z z q r) : Kept0 z p r :=
  have hr := check_step h.1 s
  ⟨hr, h.2.trans (H (good_of_check h.1) (good_of_check hr))⟩

theorem shrIter_kp0 (cfg : Middle.Cfg) : ∀ (k : Nat) {p : LProg}, inv0 p = true → Kp z z p (Middle.shrIter cfg k p)
  | 0, _, _ => .refl _
  | k + 1, _, hp => (shrRound_kp cfg (shut_of_inv hp)).trans (shrIter_kp0 cfg k (stage_shrRound cfg hp).1)

/-- **M1–M9 keep the elements of observations, from the check of the front alone.** -/
theorem m4_kp0 {k : Nat} {p q : LProg} (hc : frontCheckS p = true) (hq : m4ProgK natKeep k p = some q) : Kp z True p q := by
  have K0 : Kept0 z p p := ⟨hc, .refl _⟩
  have it : ∀ {q : LProg}, Kept0 z p q → Kept0 z p (Middle.shrIter {} k q) := fun {q} K =>
    K.step (stage_shrIter {} k (check_inv K.1)) fun _ _ => shrIter_kp0 {} k (check_inv K.1)
  have K1 := it (K0.step (stage_rec (check_inv K0.1)) fun h _ => recProg_kp h.toShut)
  have K2 := K1.step (stage_al (check_inv K1.1)) alProg_kp
  have K3 := it (K2.step (stage_cf (check_inv K2.1)) cfProg_kp)
  have K4 := K3.step (stage_cse (check_inv K3.1)) cseProg_kp
  have K5 := K4.step (stage_dearg (check_inv K4.1)) deargProg_kp
  have K6 := K5.step (stage_cid (check_inv K5.1)) cidProg_kp
  have K7 := K6.step (stage_lift (check_inv K6.1)) liftProg_kp
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact (K7.2.trans (dpProg_kp (shut_of_inv (check_inv K7.1)) hr)).trans (shrIter_kp0 {} k (inv0_dpProgK hr (check_inv K7.1)))

/-! ## The passes `instances` and `closedFix` -/

theorem orElse_kp {p r : LProg} (hr : Kp z z p r) : Kp z z p (orElse p r) := by
  unfold orElse orElseOf; split
  · exact hr
  · exact .refl _

theorem instStep_kp {k : Nat} {p : LProg} : Kp True True p (instStep natKeep k p) := by
  have e := redRun_kp (z := True) (p := p)
  unfold instStep
  dsimp only
  split
  · split
    · split
      · exact e.trans (m4_kp0 ‹_› ‹_›)
      · exact orElse_kp e
    · exact orElse_kp e
  · exact .refl _

theorem unshadow_kp {p : LProg} : Kp z z p (unshadowProg p) := by
  unfold unshadowProg
  split
  · rename_i hp
    exact rr_kp (q := (unshadow p.1, p.2)) hp (unshadow_rr (inv0_envNoLimbs hp)) (rr_refl p.2 (shut_of_inv hp).main)
  · exact .refl _

theorem fcProg_kp {p : LProg} : Kp z z p (fcProg p) := by
  rcases fcProg_spec p with e | ⟨T, h1, hE, hr⟩
  · rw [e]; exact .refl _
  · simp only [Middle.shrinkCheck, Bool.and_eq_true] at h1
    exact .of_rel (Q := FC T) hE.ind (fun _ _ _ _ => .app) hr (fun np d => rval_fc (rval_dat np d))
      (fun a _ h r => let ⟨v', ev, sv, _⟩ := fc_eval (NaturalModel.LBEvalFuel.bodiesClosed_of_B h1.2) hE h (closed_box h1.1 a) r; ⟨v', ev, sv⟩)
      (fun n _ h => rarg_fc_eq (rarg_enc (I := fun _ => false) n) h)
      fun _ _ _ _ _ h => let ⟨as', e, hl⟩ := fc_ctorApps_inv h; ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

theorem fcStep_kp {p q : LProg} : Kp z z q (fcStep p q) := by
  unfold fcStep orElseOf
  split
  · exact unshadow_kp.trans fcProg_kp
  · exact .refl _

/-! ## The pass `oneField` -/

section
open Middle.One

/-- The types of data are in the keep set of the pass. -/
theorem data_blocks : ∀ x ∈ arity, dataBlocks.contains (dataId x.1).mutualBlockName = true := by decide +kernel

/-- The constants of an observation are those of the main term. -/
theorem constsIn_box {np : Name → Nat} {L : GlobalDeclarations} {t : LBTerm} (h : Middle.InstSpec.constsIn L t = true) (a : DObs) :
    Middle.InstSpec.constsIn L (a.box np t) = true :=
  box_rel (Q := fun t _ => Middle.InstSpec.constsIn L t = true) (np' := np) (t' := t)
    (fun _ _ _ _ h1 h2 => by simp only [Middle.InstSpec.constsIn, h1, h2, Bool.and_self]) h a (a.all_of fun d => constsIn_rval (rval_dat np d))

theorem npOf_eq {L L' : GlobalDeclarations} {T : Name} (h : lookupInd L' (dataId T) = lookupInd L (dataId T)) : npOf L' T = npOf L T := by
  simp only [npOf, Middle.PG.nparsOf, h]

/-- An algebra of data reads `np` only at the types of data. -/
theorem boxA_congr {np np' : Name → Nat} (h : ∀ x ∈ arity, np' x.1 = np x.1) (d : Dat) : d.rep (boxA np') = d.rep (boxA np) :=
  Ty.rep_rel (G := boxA np') (G' := boxA np) (R := Eq) (fun _ => rfl) (fun T c xs ys hT hx => by
    show spineD T c _ = spineD T c _
    rw [List.forall₂_eq_eq_eq] at hx
    rw [h _ hT, hx]) d.ty d.el

theorem box_congr {np np' : Name → Nat} (h : ∀ x ∈ arity, np' x.1 = np x.1) (t : LBTerm) (a : DObs) : a.box np' t = a.box np t :=
  box_rel (Q := Eq) (fun _ _ _ _ h1 h2 => by rw [h1, h2]) rfl a (a.all_of (boxA_congr h))

/-- **The removal of the unreached constants keeps the elements of observations.** -/
theorem pruneC_kp {p : LProg} : Kp z z p (pruneC p) := by
  have hi : ∀ x ∈ arity, lookupInd (pruneC p).1 (dataId x.1) = lookupInd p.1 (dataId x.1) := fun x hx => pruneC_data p (data_blocks x hx)
  have hn : ∀ x ∈ arity, npOf (pruneC p).1 x.1 = npOf p.1 x.1 := fun x hx => npOf_eq (hi x hx)
  refine ⟨fun a d ⟨w, h1, h2⟩ => ⟨w, ?_, ?_⟩, fun H => ⟨fun x hx m o cd e => ?_, fun x hx hz => ?_⟩⟩
  · rw [box_congr hn, pruneC_main]
    exact pruneC_eval (fun hc => constsIn_box hc a) h1
  · exact boxP_sim (np := npOf p.1) (R := Eq) (fun _ _ h => h.symm) (fun T c as k w hT hl h =>
      ⟨as, h.symm, by rw [hn _ hT]; exact hl, by rw [hn _ hT]; exact List.forall₂_same.2 fun _ _ => rfl⟩) d h2 rfl
  · exact H.nargs x hx m o cd (by simpa only [lookupCtor, hi x hx] using e)
  · rw [hn x hx]; exact H.par x hx hz

/-- **The representation of a type by its field keeps the elements of observations.** -/
theorem ofProg_kp {p : LProg} : Kp z z p (ofProg (keepData natKeep) p) := by
  rcases ofProg_spec (keepData natKeep) p with e | ⟨T, h1, hE, hr⟩
  · rw [e]; exact .refl _
  · have hp := shut_of_inv h1
    have hT : ∀ {D c k}, (D, c, k) ∈ arity → T.get (dataId D) = none := fun h => hE.get_data (data_blocks _ h)
    refine .of_rel (Q := OF T) hE.ind (fun _ _ _ _ => .app) hr (fun np d => ?_)
      (fun a _ h r => of_eval (keepsRes_keepData keepsRes_natKeep) hp.bodies hE h (closed_box hp.closed a) r)
      (fun n _ h => rarg_of_eq (I := fun _ => false) (fun _ h => by cases h) (rarg_enc n) h) fun D c as w ⟨_, hk⟩ h => ?_
    · refine Ty.rep_rel (G := boxA np) (G' := boxA np) enc_of (fun D c xs ys hx h => OF.mkApps ?_ (.construct (hT hx))) d.ty d.el
      have : ∀ {as as' : List LBTerm}, List.Forall₂ (OF T) as as' → OFL T as as' := fun h => by
        induction h with
        | nil => exact .nil
        | cons h _ ih => exact .cons h ih
      exact this (List.rel_append (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ .box) h)
    · rcases of_ctorApps_inv as (fun n k h => by rw [hT hk] at h; cases h) h with ⟨-, as', e, hl⟩ | ⟨_, _, _, h, -⟩
      · exact ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩
      · rw [hT hk] at h; cases h

theorem oneStep_kp {k : Nat} {p q : LProg} : Kp True True q (oneStep natKeep k p q) := by
  have e : Kp True True q (redRun (ofProg (keepData natKeep) (pruneC q))) := (pruneC_kp.trans ofProg_kp).trans redRun_kp
  rcases oneStep_cases natKeep k p q with e' | ⟨-, -, e' | ⟨hc, hq⟩⟩
  · rw [e']; exact .refl _
  · rw [e']; exact e
  · exact e.trans (m4_kp0 hc hq)

end

/-- **The optional λ□ passes keep the elements of observations** (`optBox_eval` is the case `main`). -/
theorem optBox_kp {o : BoxOpts} {k : Nat} {p : LProg} : Kp True True p (optBox o k p) := by
  have hi := ite_ind (fun q => Kp True True p q) (c := o.inst) (instStep_kp (k := k)) (.refl p)
  have h1 := ite_ind (fun q => Kp True True p q) (c := o.oneField) (hi.trans (oneStep_kp (k := k) (p := p))) hi
  exact ite_ind (fun q => Kp True True p q) (c := o.fixConst) (h1.trans (fcStep_kp (p := p))) h1

end Hydropus.IO
