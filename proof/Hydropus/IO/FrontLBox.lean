import Hydropus.IO.FrontBox

/-!
# From Lean to λpure, for observations: the λ□ passes

Each pass on λ□ has a relation of terms with a rule for application, and a theorem on the evaluation of two closed related terms. `main` is related to its
image, and a number or an element of data to itself, so an observation is related to the observation of the image. A related value of an element is a value
of the same element (`Kp`). This does not say that a pass commutes with application: a pass reads the main term, and may change `main x` where it does not
change `main`.

* `Shut p`, `Good p`: what these theorems need of a program. `WfLB` gives it, and so does the check `frontCheckS` alone: the optional passes run M1–M9 on a
  program for which only this check is known (`FrontOpt.lean`).
* `StageO z z' f`: the pass `f` keeps the elements of observations. `stageO_box`: all passes from the front to the optional ones. The removal of the
  parameters (`dpProg_kp`) is the one that changes the terms of data.
* `etaOps_kp`: the expansion of the operations keeps them too.
-/

open Lean EraseProof AsmNat
open LcnfProof LcnfProof.PassB.N
open Middle.LBoxNat Middle.LBoxWf
open Pipeline Pipeline.Spec

namespace Hydropus.IO

variable {z z' z'' : Prop}

/-- The pass `f` keeps the elements of observations. -/
def StageO (z z' : Prop) (f : LProg → Option LProg) : Prop := ∀ p q, WfLB p → f p = some q → Kp z z' p q

theorem stageO_comp {f g : LProg → Option LProg} (hs : LBoxStage_statement f) (hf : StageO z z' f) (hg : StageO z' z'' g) :
    StageO z z'' fun p => (f p).bind g := by
  intro p r hp h
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
  exact (hf p q hp hq).trans (hg q r (hs.1 p q hp hq) hr)

/-! ## What the relations need of a program -/

/-- The main term and the bodies are closed, and no binder is `limbs`. -/
structure Shut (p : LProg) : Prop where
  closed : closedn 0 p.2 = true
  bodies : NaturalModel.LBEvalFuel.BodiesClosed p.1
  main : noLimbs p.2 = true
  env : EnvNoLimbs p.1

/-- Also, the realised operations have the declarations of their results. -/
structure Good (p : LProg) : Prop extends Shut p where
  rgood : RGoodS p.1

theorem shut_of_inv {p : LProg} (h : inv0 p = true) : Shut p := by
  have hi := inv0_spec h
  simp only [Middle.shrinkCheck, noLimbsProg, Bool.and_eq_true] at hi
  exact ⟨hi.1.1, inv0_bodiesClosed h, hi.2.1, inv0_envNoLimbs h⟩

/-- The check on the output of the front is enough. -/
theorem good_of_check {p : LProg} (h : frontCheckS p = true) : Good p := by
  simp only [frontCheckS, Bool.and_eq_true] at h
  exact ⟨shut_of_inv h.1, rgoodS_of_B h.2⟩

theorem good_of_wf {p : LProg} (h : WfLB p) : Good p := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  exact ⟨⟨h.closed, h.bodies, hnl.1, envNoLimbs_of_B hnl.2⟩, h.rgood⟩

theorem shut_of_wf {p : LProg} (h : WfLB p) : Shut p := (good_of_wf h).toShut

/-! ## A pass with each relation -/

/-- The lists of the relations, as lists of related terms. -/
theorem rel_list {R : LBTerm → LBTerm → Prop} {as as' : List LBTerm} (hl : as.length = as'.length)
    (h : ∀ {i : Nat} {a}, as[i]? = some a → ∃ a', as'[i]? = some a' ∧ R a a') : List.Forall₂ (fun a a' => a ∈ as ∧ a' ∈ as' ∧ R a a') as as' :=
  List.forall₂_iff_get.2 ⟨hl, fun k h1 h2 => by
    obtain ⟨a', e, hr⟩ := h (List.getElem?_eq_getElem h1)
    rw [List.getElem?_eq_getElem h2] at e
    cases e
    exact ⟨List.getElem_mem _, List.getElem_mem _, hr⟩⟩

theorem ss_kp {p q : LProg} (hp : Shut p) (hE : EnvSS RNatS p.1 q.1) (hr : SS RNatS p.1 q.1 p.2 q.2) : Kp z z p q :=
  .of_rel (Q := SS RNatS p.1 q.1) hE.ind (fun _ _ _ _ => .app) hr (fun np d => (rval_dat np d).ss)
    (fun a _ h r => let ⟨v', ev, sv, _⟩ := ss_evalR hp.bodies hE h (closed_box hp.closed a) r; ⟨v', ev, sv⟩)
    (fun n _ h => (rarg_enc (I := fun _ => false) n).ss_eq h)
    fun _ _ _ _ _ h => let ⟨as', e, hl⟩ := ss_ctorApps_inv h; ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

theorem pss_kp {p q : LProg} (hp : Good p) (hq : Good q) (hE : PEnvS p.1 q.1) (hr : PSS RNatS p.1 q.1 p.2 q.2) : Kp z z p q :=
  .of_rel (R := PSS RNatS p.1 q.1) (Q := fun v w => PSS RNatS p.1 q.1 v w ∧ LBEvalS RNatS defaultFlags p.1 v v ∧ NcsDeep q.1 w) hE.ind
    (fun _ _ _ _ => .app) hr (fun np d => (rval_dat np d).pss)
    (fun a v h r => let ⟨v', ev, sv, _⟩ := ps_evalS hp.bodies hq.bodies hE hq.rgood h (closed_box hp.closed a) r (closed_box hq.closed a)
      ⟨v', ev, sv, evalS_idem hp.rgood h, evalS_ncsDeep ev⟩)
    (fun n _ h => PSS.decS_eq h.1 (decS_enc n))
    fun T c as w _ ⟨h, hv, hn⟩ => by
      have hs := self_args as hv
      obtain ⟨as', rfl, hl⟩ := ps_ctorApps_inv hn.ncsS (spineFixed_ctorSpine as fun x hx => evalS_fixed RealizerWF.fixed (hs x hx)) h
      exact ⟨as', rfl, (rel_list hl.length hl.get).imp fun _ _ h => ⟨h.2.2, hs _ h.1, hn.mkApps_args _ h.2.1⟩⟩

theorem shrRound_kp (cfg : Middle.Cfg) {p : LProg} (hp : Shut p) : Kp z z p (Middle.shrRound cfg p) :=
  ss_kp hp (shrEnv_ss cfg hp.env) (shr_ss cfg hp.env p.2 hp.main)

theorem recProg_kp {p : LProg} (hp : Shut p) : Kp z z p (Middle.PG.recProg p) :=
  ss_kp hp (recProg_envSS hp.env) (recT_ss hp.env p.2 hp.main)

theorem alProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.alProg p)) : Kp z z p (Middle.PG.alProg p) :=
  pss_kp hp hq (mapBodies_envS hp.env fun b hb => alT_pss b hb) (alT_pss p.2 hp.main)

theorem cfProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.cfProg p)) : Kp z z p (Middle.PG.cfProg p) :=
  pss_kp hp hq (mapBodies_envS hp.env fun b hb => cfT_pss b hb) (cfT_pss p.2 hp.main)

theorem cseProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.cseProg p)) : Kp z z p (Middle.PG.cseProg p) :=
  pss_kp hp hq (mapBodies_envS hp.env fun b hb => cseT_pss b hb) (cseT_pss p.2 hp.main)

theorem deargProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.deargProg p)) : Kp z z p (Middle.PG.deargProg p) :=
  pss_kp hp hq (mapBodies_app_envS hp.env (fun b hb => deT_pss hp.env b hb) (deargNew_some _ _)) (deT_pss hp.env p.2 hp.main)

theorem cidProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.cidProg p)) : Kp z z p (Middle.PG.cidProg p) :=
  pss_kp hp hq (cidProg_envS hp.env) (cidT_pss p.2 hp.main)

theorem liftProg_kp {p : LProg} (hp : Good p) (hq : Good (Middle.PG.liftProg p)) : Kp z z p (Middle.PG.liftProg p) :=
  pss_kp hp hq (liftProg_envS hp.env) (liftT_pss p.2 hp.main)

/-! ## The removal of the parameters -/

/-- The parameters of the types of data that stay are those of `Bool`. -/
theorem keep_dat : ∀ x ∈ arity, natKeep (dataId x.1).mutualBlockName = true → x.1 = ``Bool := by decide +kernel

theorem npOf_dp {L L' : GlobalDeclarations} (hE : DPKEnv natKeep L L') (T : Name) : npOf L' T = kpOf natKeep L (dataId T) := by
  simp only [npOf, Middle.PG.nparsOf, kpOf, hE.ind]
  cases lookupInd L (dataId T) <;> simp [noParsK]

/-- **The pass that removes the parameters**: an element loses them in its term and in its value. -/
theorem dpProg_kp {p q : LProg} (hp : Shut p) (hq : dpProgK natKeep p = some q) : Kp z True p q := by
  have hE := dpProgK_env hq
  have hl : ∀ {as as'}, DPKL natKeep p.1 q.1 as as' → List.Forall₂ (DPK natKeep p.1 q.1) as as' := fun h =>
    (rel_list h.length h.get).imp fun _ _ h => h.2.2
  have hl' : ∀ {as as'}, List.Forall₂ (DPK natKeep p.1 q.1) as as' → DPKL natKeep p.1 q.1 as as' := fun h => by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have hd : ∀ d : Dat, DPK natKeep p.1 q.1 (d.rep (boxA (npOf p.1))) (d.rep (boxA (npOf q.1))) := fun d =>
    Ty.rep_rel (G := boxA (npOf p.1)) (G' := boxA (npOf q.1)) (fun n => (RVal.enc (I := fun _ => false) n).dpk fun _ h => by cases h) (fun T c xs ys _ hx => by
      have e : List.replicate (npOf p.1 T) LBTerm.box ++ xs
          = List.replicate (rmOf natKeep p.1 (dataId T)) .box ++ (List.replicate (kpOf natKeep p.1 (dataId T)) .box ++ xs) := by
        rw [← List.append_assoc, List.replicate_append_replicate, rmOf_add_kpOf]; rfl
      show DPK _ _ _ (mkApps _ _) (mkApps _ _)
      rw [e, npOf_dp hE]
      exact .ctorApp (by simp) (hl' (List.rel_append (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ .box) hx))) d.ty d.el
  refine ⟨fun a d ⟨w, h1, h2⟩ => ?_, fun H => ⟨fun x hx m o cd e => ?_, fun x hx _ => ?_⟩⟩
  · obtain ⟨w', ew, sw, -⟩ := dpK_evalR keepsRes_natKeep hp.bodies hE (dpProgK_axSame hq) h1 (closed_box hp.closed a)
      (box_rel (fun _ _ _ _ => .app) (dpProgK_rel hq) a (a.all_of hd))
    refine ⟨w', ew, boxP_sim (fun n _ h => (rarg_enc (I := fun _ => false) n).dpk_eq (fun _ h => by cases h) h) (fun T c as k w _ hk hr => ?_) d h2 sw⟩
    obtain ⟨as', rfl, hle, h⟩ := dp_ctor_inv hr as rfl
    have e := rmOf_add_kpOf natKeep p.1 (dataId T)
    change _ = npOf p.1 T at e
    refine ⟨as', rfl, ?_, ?_⟩
    · have := h.length; rw [List.length_drop] at this; rw [npOf_dp hE]; omega
    · have := List.forall₂_drop (kpOf natKeep p.1 (dataId T)) (hl h)
      rwa [List.drop_drop, e, ← npOf_dp hE] at this
  · rw [hE.ctor, Option.map_eq_some_iff] at e
    obtain ⟨⟨m', o', cd'⟩, h, e⟩ := e
    cases e
    exact H.nargs x hx _ _ _ h
  · rw [npOf_dp hE, kpOf]
    split
    · exact H.par x hx (.inr (keep_dat x hx ‹_›))
    · rfl

/-! ## The passes on well-formed programs -/

theorem stageO_shrIter (cfg : Middle.Cfg) (k : Nat) : StageO z z fun p => some (Middle.shrIter cfg k p) := by
  induction k with
  | zero => intro p q _ hq; cases hq; exact .refl _
  | succ k ih => intro p q hp hq; exact (shrRound_kp cfg (shut_of_wf hp)).trans (ih _ q (wfLB_shrRound cfg hp) hq)

theorem stageO_rec : StageO z z fun p => some (Middle.PG.recProg p) := by
  intro p q hp hq; cases hq; exact recProg_kp (shut_of_wf hp)

theorem stageO_uf : StageO z z fun p => some (Middle.Unrec.ufProg p) := by
  intro p q hp hq
  cases hq
  have hs := shut_of_wf hp
  exact .of_rel (Q := Middle.Unrec.UF) (Middle.Unrec.ufProg_env hs.env).ind (fun _ _ _ _ => .app) (Middle.Unrec.ufT_uf p.2 hs.main)
    (fun np d => Middle.Unrec.rval_uf (rval_dat np d))
    (fun a v h r => Middle.Unrec.uf_eval hp.bodies hp.rgood (Middle.Unrec.ufProg_env hs.env) h (closed_box hp.closed a) r)
    (fun n _ h => Middle.Unrec.rarg_uf_eq (rarg_enc (I := fun _ => false) n) h)
    fun _ _ _ _ _ h => let ⟨as', e, hl⟩ := Middle.Unrec.uf_ctorApps_inv h; ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

theorem stageO_al : StageO z z fun p => some (Middle.PG.alProg p) := by
  intro p q hp hq; cases hq; exact alProg_kp (good_of_wf hp) (good_of_wf (wfLB_alProg hp))

theorem stageO_cf : StageO z z fun p => some (Middle.PG.cfProg p) := by
  intro p q hp hq; cases hq; exact cfProg_kp (good_of_wf hp) (good_of_wf (wfLB_cfProg hp))

theorem stageO_cse : StageO z z fun p => some (Middle.PG.cseProg p) := by
  intro p q hp hq; cases hq; exact cseProg_kp (good_of_wf hp) (good_of_wf (wfLB_cseProg hp))

theorem stageO_dearg : StageO z z fun p => some (Middle.PG.deargProg p) := by
  intro p q hp hq; cases hq; exact deargProg_kp (good_of_wf hp) (good_of_wf (wfLB_deargProg hp))

theorem stageO_cid : StageO z z fun p => some (Middle.PG.cidProg p) := by
  intro p q hp hq; cases hq; exact cidProg_kp (good_of_wf hp) (good_of_wf (wfLB_cidProg hp))

theorem stageO_lift : StageO z z fun p => some (Middle.PG.liftProg p) := by
  intro p q hp hq; cases hq; exact liftProg_kp (good_of_wf hp) (good_of_wf (wfLB_liftProg hp))

theorem stageO_dp : StageO z True (dpProgK natKeep) := fun _ _ hp hq => dpProg_kp (shut_of_wf hp) hq

/-! ## The composition -/

theorem stageO_unrec (k : Nat) : StageO z z fun p => some (Middle.Unrec.unrecProg k p) := fun p q hp hq =>
  stageO_comp (lboxStage_comp (lboxStage_comp m1 Middle.Unrec.ufProg_stage) (m2 (Middle.Unrec.ufRounds k p)))
    (stageO_comp (lboxStage_comp m1 Middle.Unrec.ufProg_stage) (stageO_comp m1 stageO_rec stageO_uf) (stageO_shrIter {} (Middle.Unrec.ufRounds k p)))
    stageO_uf p q hp hq

/-- The passes `m4Prog`: the order of `m4Prog_stage19`. -/
theorem stageO_m4 (k : Nat) : StageO z True (Middle.M4.m4Prog k) := by
  have s2 := lboxStage_comp m1 (m2 k)
  have s3 := lboxStage_comp s2 m3
  have s4 := lboxStage_comp s3 m4
  have s5 := lboxStage_comp s4 (m2 k)
  have s6 := lboxStage_comp s5 m5
  have s7 := lboxStage_comp s6 m6
  have s8 := lboxStage_comp s7 m7
  have s9 := lboxStage_comp s8 m8
  have s10 := lboxStage_comp s9 m9
  have S := stageO_comp (z := z) s10 (stageO_comp s9 (stageO_comp s8 (stageO_comp s7 (stageO_comp s6 (stageO_comp s5 (stageO_comp s4 (stageO_comp s3
    (stageO_comp s2 (stageO_comp m1 stageO_rec (stageO_shrIter {} k)) stageO_al) stageO_cf) (stageO_shrIter {} k)) stageO_cse) stageO_dearg)
    stageO_cid) stageO_lift) stageO_dp) (stageO_shrIter {} k)
  intro p q hp hq
  refine S p q hp ?_
  rw [← hq]
  simp only [Middle.M4.m4Prog, Middle.PG.pgProg, Option.bind_some]
  cases dpProgK natKeep _ <;> rfl

/-- **The passes from the front to the optional ones keep the elements of observations** (`boxProg_stage` has the case `main`). -/
theorem stageO_box (k : Nat) : StageO z True (Middle.Unrec.boxProg k) :=
  stageO_comp (Middle.Unrec.unrecProg_stage k) (stageO_unrec k) (stageO_m4 k)

/-- **The expansion of the operations keeps the elements of observations** (`etaOps_firstOrder` is the case `main`). -/
theorem etaOps_kp {p : LProg} (hp : WfLBN p) : Kp z z p (Middle.EtaOps.etaOps p) :=
  .of_rel (Q := Middle.SatLBInst.ER p.1 (Middle.EtaOps.etaOps p).1) (Middle.SatLBInst.eEnv_mapBodiesE p.1).ind (fun _ _ _ _ => .app)
    (Middle.SatLBInst.ER_etaA 0 p.2) (fun _ _ => .refl _)
    (fun a _ h r => Middle.SatLBInst.er_eval hp.bodies (Middle.SatLBInst.bodiesClosed_mapBodiesE (lenv := p.1) hp.bodies)
      (Middle.SatLBInst.eEnv_mapBodiesE p.1) (Middle.SatLBInst.rgoodS_of_axResOK hp.axRes)
      (Middle.SatLBInst.rgoodS_of_axResOK (Middle.EtaOps.axResOK_etaOps (p := p) hp.axRes)) h (closed_box hp.closed a) r)
    (fun _ _ h => Middle.EtaOps.er_enc h)
    fun _ _ _ _ _ h => let ⟨as', e, hl⟩ := h.ctorApps_inv; ⟨as', e, (rel_list hl.length hl.get).imp fun _ _ h => h.2.2⟩

end Hydropus.IO
