import Middle.Shrink.Fun
import Middle.Shrink.Wfix
import Middle.Shrink.Wfix0
import Pipeline.Instances
import LcnfProof.PassB5.Input

/-!
# The check of the shrink pass

A round `shrRound cfg` applies inlining and shrink reduction to the main term and to every constant
body of a λ□ program.

* `shrinkCheck p`: the main term and the stored bodies of `p` are closed (Boolean).
* `shrRound_closed`: a round keeps the main term and the bodies closed.
-/

open Lean EraseProof EraseProof.Boundary IRSem.LBox Pipeline

namespace Middle

variable {lenv lenv' : GlobalDeclarations}

theorem EnvSim.foArity (hE : EnvSim lenv lenv') (i : InductiveId) (c : Nat) :
    Boundary.foArity lenv' i c = Boundary.foArity lenv i c := by
  simp only [Boundary.foArity, hE.ctor]

theorem EnvSim.foSat (hE : EnvSim lenv lenv') {w : LBTerm} (h : FoSat lenv w) : FoSat lenv' w := by
  induction h with
  | box => exact .box
  | prim => exact .prim
  | construct hl _ ih =>
    exact .construct (by rw [hE.foArity]; exact hl) ih

theorem SimL.eq_of_forall {lenv₀ : GlobalDeclarations} :
    ∀ {args as' : List LBTerm}, (∀ a ∈ args, ∀ x, Sim lenv₀ a x → x = a) → SimL lenv₀ args as' →
      as' = args
  | [], [], _, .nil => rfl
  | a :: args, _ :: _, ih, .cons ha has => by
    rw [ih a List.mem_cons_self _ ha,
      SimL.eq_of_forall (fun b hb x hx => ih b (List.mem_cons_of_mem _ hb) x hx) has]

/-- On a first-order value, `Sim` is the identity. -/
theorem Sim.eq_of_foSat {lenv₀ : GlobalDeclarations} {w x : LBTerm} (hw : FoSat lenv' w)
    (h : Sim lenv₀ w x) : x = w := by
  induction hw generalizing x with
  | box => exact sim_box_inv h
  | prim => exact sim_prim_inv h
  | construct _ _ ih =>
    obtain ⟨as', rfl, hs⟩ := sim_ctorApps_inv h
    rw [SimL.eq_of_forall (fun a ha x hx => ih a ha hx) hs]

/-- **One round.** -/
theorem shrRound_correct (cfg : Cfg) (hcl : BodiesClosed lenv) {t v : LBTerm}
    (ht : closedn 0 t = true) (hv : Ref lenv t v) (hs : FoSat lenv v) :
    Ref (shrEnv cfg lenv) (shr cfg lenv t) v ∧ FoSat (shrEnv cfg lenv) v := by
  obtain ⟨v', ev, sv, -⟩ := sim_eval hcl (shrEnv_sim cfg) hv ht (shr_sim cfg t)
  rw [Sim.eq_of_foSat hs sv] at ev
  exact ⟨ev, (shrEnv_sim cfg).foSat hs⟩

/-- A round preserves the closedness of the term and of the bodies. -/
theorem shrRound_closed (cfg : Cfg) {p : GlobalDeclarations × LBTerm} (hcl : BodiesClosed p.1)
    (ht : closedn 0 p.2 = true) :
    BodiesClosed (shrRound cfg p).1 ∧ closedn 0 (shrRound cfg p).2 = true :=
  ⟨shrEnv_bodiesClosed cfg hcl, Sim.closedn (shr_sim cfg p.2) 0 ht⟩

theorem shrIter_closed (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm},
    BodiesClosed p.1 → closedn 0 p.2 = true →
    BodiesClosed (shrIter cfg n p).1 ∧ closedn 0 (shrIter cfg n p).2 = true
  | 0, _, hcl, ht => ⟨hcl, ht⟩
  | n + 1, p, hcl, ht => by
    obtain ⟨h1, h2⟩ := shrRound_closed cfg hcl ht
    exact shrIter_closed cfg n h1 h2

/-- **`n` rounds.** -/
theorem shrIter_correct (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm} {v : LBTerm},
    BodiesClosed p.1 → closedn 0 p.2 = true → Ref p.1 p.2 v → FoSat p.1 v →
    Ref (shrIter cfg n p).1 (shrIter cfg n p).2 v ∧ FoSat (shrIter cfg n p).1 v
  | 0, _, _, _, _, hv, hs => ⟨hv, hs⟩
  | n + 1, p, _, hcl, ht, hv, hs => by
    obtain ⟨hv', hs'⟩ := shrRound_correct cfg hcl ht hv hs
    obtain ⟨h1, h2⟩ := shrRound_closed cfg hcl ht
    exact shrIter_correct cfg n h1 h2 hv' hs'

/-- **The conditions of `envCheck` after shrinking**: closed term, `wfix`, closed bodies and
`LenvWfix` (the hypotheses of `ref_to_evalEnv`) hold for the shrunk program when `envCheck` holds
for the input. -/
theorem shrIter_envConds (cfg : Cfg) (n : Nat) {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : envCheck lenv tb = true) :
    closedn 0 (shrIter cfg n (lenv, tb)).2 = true ∧
      LcnfProof.LBEnv.wfix (shrIter cfg n (lenv, tb)).2 = true ∧
      LcnfProof.LBEnv.BodiesClosedL (shrIter cfg n (lenv, tb)).1 ∧
      LcnfProof.LBEnv.LenvWfix (shrIter cfg n (lenv, tb)).1 := by
  obtain ⟨hc, hw, hb, hl⟩ := envCheck_spec h
  obtain ⟨hb', hc'⟩ := shrIter_closed cfg n (p := (lenv, tb)) hb hc
  obtain ⟨hl', hw'⟩ := shrIter_wfix cfg n (p := (lenv, tb)) hl hw
  exact ⟨hc', hw', hb', hl'⟩

/-- **Pass B's `inputCheck` after shrinking**, from the closedness of the input. -/
theorem shrIter_inputCheck (cfg : Cfg) (n : Nat) {lenv : GlobalDeclarations} {tb : LBTerm}
    (hc : closedn 0 tb = true) (hb : BodiesClosed lenv) :
    LcnfProof.PassB.inputCheck (shrIter cfg n (lenv, tb)).1 (shrIter cfg n (lenv, tb)).2 = true := by
  obtain ⟨hb', hc'⟩ := shrIter_closed cfg n (p := (lenv, tb)) hb hc
  exact LcnfProof.PassB5.inputCheck_of_closed hc' hb'

theorem bodiesClosedB_shrEnv (cfg : Cfg) {lenv : GlobalDeclarations}
    (h : NaturalModel.LBEvalFuel.bodiesClosedB lenv = true) :
    NaturalModel.LBEvalFuel.bodiesClosedB (shrEnv cfg lenv) = true := by
  unfold NaturalModel.LBEvalFuel.bodiesClosedB shrEnv at *
  rw [List.all_map]
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb =>
    obtain ⟨body⟩ := cb
    cases body with
    | none => rfl
    | some b =>
      simp only [Function.comp_apply, shrDecl] at h1 ⊢
      exact Sim.closedn (shr_sim cfg b) 0 h1

theorem lenvWfixB_shrEnv (cfg : Cfg) {lenv : GlobalDeclarations}
    (h : LcnfProof.LBEnv.lenvWfixB lenv = true) :
    LcnfProof.LBEnv.lenvWfixB (shrEnv cfg lenv) = true := by
  have hw := LcnfProof.LBEnv.lenvWfix_of_B h
  unfold LcnfProof.LBEnv.lenvWfixB shrEnv at *
  rw [List.all_map]
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb =>
    obtain ⟨body⟩ := cb
    cases body with
    | none => rfl
    | some b =>
      simp only [Function.comp_apply, shrDecl] at h1 ⊢
      exact Sim.wfix hw (shr_sim cfg b) h1

/-- **`envCheck` after shrinking**, from `envCheck` of the input. -/
theorem shrIter_envCheck (cfg : Cfg) : ∀ (n : Nat) {lenv : GlobalDeclarations} {tb : LBTerm},
    envCheck lenv tb = true →
    envCheck (shrIter cfg n (lenv, tb)).1 (shrIter cfg n (lenv, tb)).2 = true
  | 0, _, _, h => h
  | n + 1, lenv, tb, h => by
    have h' := h
    simp only [envCheck, Bool.and_eq_true] at h'
    obtain ⟨⟨⟨hc, hw⟩, hb⟩, hl⟩ := h'
    obtain ⟨-, hc'⟩ := shrRound_closed cfg (p := (lenv, tb))
      (NaturalModel.LBEvalFuel.bodiesClosed_of_B hb) hc
    obtain ⟨-, hw'⟩ := shrRound_wfix cfg (p := (lenv, tb)) (LcnfProof.LBEnv.lenvWfix_of_B hl) hw
    have : envCheck (shrRound cfg (lenv, tb)).1 (shrRound cfg (lenv, tb)).2 = true := by
      simp only [envCheck, Bool.and_eq_true]
      exact ⟨⟨⟨hc', hw'⟩, bodiesClosedB_shrEnv cfg hb⟩, lenvWfixB_shrEnv cfg hl⟩
    exact shrIter_envCheck cfg n this

/-- The check of the shrink pass: closed main term and closed stored bodies. -/
def shrinkCheck (p : GlobalDeclarations × LBTerm) : Bool :=
  closedn 0 p.2 && NaturalModel.LBEvalFuel.bodiesClosedB p.1

/-- **Shrink reduction and inlining as a pass** on λ□ with first-order results. -/
def shrinkPass (cfg : Cfg) (n : Nat) : Pass LBoxFO LBoxFO where
  Err := Empty
  compile p := .ok (shrIter cfg n p)
  check := shrinkCheck
  Rel _ v w := w = v
  correct := by
    rintro p q v hk hq ⟨hv, hs⟩
    cases hq
    simp only [shrinkCheck, Bool.and_eq_true] at hk
    exact ⟨v, shrIter_correct cfg n (NaturalModel.LBEvalFuel.bodiesClosed_of_B hk.2) hk.1 hv hs,
      rfl⟩

/-- The default configuration: inlining bound 60, three rounds. -/
def shrinkDefault : Pass LBoxFO LBoxFO := shrinkPass {} 3

/-- Shrinking before the change of semantics to λ□env and pass B: `shrinkPass ≫ bridge ≫ pass B`. -/
def shrinkThenB (cfg : Cfg) (n : Nat) : Pass LBoxFO PureL :=
  (shrinkPass cfg n).comp (bridge.comp passBPass)

/-- The composite on first-order results, at the shrunk program. -/
theorem shrinkThenB_correct (cfg : Cfg) (n : Nat) {lenv : GlobalDeclarations} {t w : LBTerm}
    {P : LcnfProof.Impure.IProg}
    (hk : shrinkCheck (lenv, t) = true)
    (hk' : envCheck (shrIter cfg n (lenv, t)).1 (shrIter cfg n (lenv, t)).2 = true)
    (hin : LcnfProof.PassB.inputCheck (shrIter cfg n (lenv, t)).1 (shrIter cfg n (lenv, t)).2 = true)
    (hP : LcnfProof.PassB.passB (shrIter cfg n (lenv, t)) = .ok P)
    (hw : Ref lenv t w) (hs : FoSat lenv w) :
    ∃ u, PureL.Eval P u ∧ (shrinkThenB cfg n).Rel (lenv, t) w u := by
  have hc : (shrinkThenB cfg n).check (lenv, t) = true :=
    Pass.comp_check_of (A := shrinkPass cfg n) (q := shrIter cfg n (lenv, t)) rfl hk
      (Pass.comp_check_of (A := bridge) (B := passBPass) rfl hk' hin)
  have hq : (shrinkThenB cfg n).compile (lenv, t) = .ok P :=
    Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr ⟨_, rfl, hP⟩⟩
  exact (shrinkThenB cfg n).correct hc hq ⟨hw, hs⟩

end Middle
