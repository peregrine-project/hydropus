import Middle.Inline.Hyd.Text

/-!
# The kernel front's compiler with one more stage on λ□

* `checkedStage f`: the program `f p` where the two Boolean checks of `WfLB` accept it, else `p`. So a stage needs a proof only of
  its simulation (`checkedStage_ok`); a program that the checks refuse is compiled as before.
* `Stage`: a function on λ□ programs with its `LBoxStage_statement`.
* `compileKS st n₀`: the front, `etaOps`, the stage, then `tailK4 n₀`. `compileKS_id`: at the stage that does nothing it is `compileK4E`.
* `Route.frontTextS`, `Route.frontTextS_correct_env`: the text and its theorem, in the form of `Route.frontText_correct_env`.

Counterpart: the composition of passes, `correct_rel_compose` (CertiRocq, `LambdaANF/toplevel_theorems.v:901`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Word

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps
open Middle.LBoxNat (frontCheckS)
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open LcnfProof.PassB.N (LBEvalS RNatS natChecks)

/-! ## Stages -/

/-- `f p` if the checks of `WfLB` accept it, else `p`. -/
def checkedStage (f : LProg → LProg) (p : LProg) : LProg :=
  let q := f p
  if frontCheckS q && natChecks q.1 q.2 then q else p

/-- **A stage from its simulation**: well-formedness is checked. -/
theorem checkedStage_ok {f : LProg → LProg}
    (h : ∀ p w, WfLB p → WfLB (f p) → LBEvalS RNatS defaultFlags p.1 p.2 w →
      ∃ w', LBEvalS RNatS defaultFlags (f p).1 (f p).2 w' ∧ ∀ n, w = enc n → w' = enc n) :
    LBoxStage_statement fun p => some (checkedStage f p) := by
  have key : ∀ p, WfLB p → (checkedStage f p = f p ∧ WfLB (f p)) ∨ checkedStage f p = p := by
    intro p _
    unfold checkedStage
    dsimp only
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      exact .inl ⟨rfl, wfLB_of_checks hc.1 hc.2⟩
    · exact .inr rfl
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hw => ?_⟩
  · cases hq
    rcases key p hp with ⟨e, hf⟩ | e <;> rw [e]
    · exact hf
    · exact hp
  · cases hq
    rcases key p hp with ⟨e, hf⟩ | e <;> rw [e]
    · exact h p w hp hf hw
    · exact ⟨w, hw, fun _ e => e⟩

/-- A stage on λ□ with its correctness. -/
structure Stage where
  f : LProg → LProg
  sound : LBoxStage_statement fun p => some (f p)

/-- The stage that does nothing. -/
def Stage.id : Stage := ⟨fun p => p, fun _ _ hp h => by cases h; exact hp, fun _ _ w _ h hw => by cases h; exact ⟨w, hw, fun _ e => e⟩⟩

/-- The stage `st` for the programs that meet `c`; the others stay as they are. -/
def Stage.when (c : LProg → Bool) (st : Stage) : Stage :=
  ⟨fun p => if c p then st.f p else p, fun p _ hp h => by
      cases h
      show WfLB (if c p then st.f p else p)
      split
      · exact st.sound.1 p _ hp rfl
      · exact hp, fun p _ w hp h hw => by
      cases h
      show ∃ w', LBEvalS RNatS defaultFlags (if c p then st.f p else p).1 (if c p then st.f p else p).2 w' ∧ _
      split
      · exact st.sound.2 p _ w hp rfl hw
      · exact ⟨w, hw, fun _ e => e⟩⟩

/-- Two stages, one after the other. -/
def Stage.comp (a b : Stage) : Stage := ⟨fun p => b.f (a.f p), lboxStage_comp a.sound b.sound⟩

/-! ## The compiler -/

/-- **The kernel front's compiler with a stage** between `etaOps` and `tailK4`. `o`: the optional λ□ passes, as in `compileK4E`. -/
def compileKS (st : Stage) (n₀ : Nat) (p : FrontProg) (o : Middle.Red.BoxOpts := .off) :=
  compileComp (compileComp frontM fun L => (.ok (st.f (etaOps L)) : Except Empty LProg)) (tailK4 n₀ o).compile p

theorem compileKS_ok {st : Stage} {n₀ : Nat} {o : Middle.Red.BoxOpts} {p : FrontProg} {ds : Array (Decl .impure)}
    (hc : compileKS st n₀ p o = .ok ds) : ∃ L, frontM p = .ok L ∧ (tailK4 n₀ o).compile (st.f (etaOps L)) = .ok ds := by
  obtain ⟨L', h1, h2⟩ := compileComp_ok.mp hc
  obtain ⟨L, h0, he⟩ := compileComp_ok.mp h1
  cases he
  exact ⟨L, h0, h2⟩

/-- At the stage that does nothing the compiler is `compileK4E`. -/
theorem compileKS_id (n₀ : Nat) (p : FrontProg) (o : Middle.Red.BoxOpts) : compileKS .id n₀ p o = compileK4E n₀ p o := rfl

/-- `compileKS` on a front source, for running. -/
def runKS (st : Stage) (n₀ : Nat) (s : FrontSrc) (o : Middle.Red.BoxOpts := .off) : Option (Array (Decl .impure)) :=
  match frontMDOf s.view s.cfg s.e with
  | .ok L =>
    match (tailK4 n₀ o).compile (st.f (etaOps L)) with
    | .ok ds => some ds
    | .error _ => none
  | .error _ => none

/-- With the stage that does nothing the run is the one of `compileK4E`. -/
theorem runKS_id (n₀ : Nat) (s : FrontSrc) (o : Middle.Red.BoxOpts) : runKS .id n₀ s o = runKE n₀ s o := by
  unfold runKS runKE
  generalize frontMDOf s.view s.cfg s.e = x
  rcases x with _ | L <;> rfl

theorem compileKS_of_run {st : Stage} {n₀ : Nat} {o : Middle.Red.BoxOpts} {s : FrontSrc} {p : FrontProg} (hv : p.view = s.view)
    (hc : p.cfg = s.cfg) (he : p.e = s.e) {ds : Array (Decl .impure)} (h : runKS st n₀ s o = some ds) :
    compileKS st n₀ p o = .ok ds := by
  unfold runKS at h
  split at h
  · rename_i L hL
    split at h
    · rename_i ds' hds'
      cases h
      refine compileComp_ok.mpr ⟨st.f (etaOps L), compileComp_ok.mpr ⟨L, ?_, rfl⟩, hds'⟩
      rw [frontM_eq, hv, hc, he, hL]
    · cases h
  · cases h

/-! ## From Lean to λpure -/

/-- **From Lean to λpure with a stage**, at a front program of a source that passes the checks: `leanPure_at` for `compileKS`. -/
theorem leanPureS_at (st : Stage) {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) {n₀ : Nat} {o : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hcp : compileKS st n₀ p o = .ok ds) {n : Nat} (hev : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨L, hL, hds⟩ := compileKS_ok hcp
  obtain ⟨hwn, hod⟩ := Middle.Inline.Hyd.frontWf_at hcfg hP hv hcf he hF hM hOp hf hc hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  have hLv : LBoxN.Eval L n := Middle.Typed.frontEval_at hcfg hP hv hcf he hF hM hOp hf hc hL n hev
  have hw' := st.sound.1 _ _ hwq rfl
  obtain ⟨w, hw, e⟩ := st.sound.2 _ _ (enc n) hwq rfl (etaOps_firstOrder hwn hLv)
  cases e n rfl
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀ o).correct hw' hds hw
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀ o).wf hw' hds⟩

/-! ## The text -/

open Middle.RouteRR.RcM (VBuilt)

/-- **What the driver writes for a front source, with a stage**: `Route.frontText` with `runKS st 3` for `runKE 3`. -/
def frontTextS (st : Stage) (r : Middle.Inline.Hyd.Route) (s : FrontSrc) : Except String (Array (Decl .impure) × String) :=
  if frontEndB s then
    if frontChecksCB s then
      match runKS st 3 s r.box with
      | some ds =>
        match r.text ds with
        | .ok txt => .ok (ds, txt)
        | .error e => .error e
      | none => .error "the compiler of the theorem (compileKS 3) gives no program"
    else .error "frontChecksCB is false"
  else .error "frontEndB is false"

/-- **The theorem of the driver with a stage**: `Route.frontText_correct_env` for `compileKS`. -/
theorem frontTextS_correct_env (st : Stage) {r : Middle.Inline.Hyd.Route} {s : FrontSrc} {fs ks : List Nat} (hcfg : s.cfg = cfgK)
    (h : Lazy.envCheckD fs ks s = true)
    {ds : Array (Decl .impure)} {txt : String} (ht : frontTextS st r s = .ok (ds, txt)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧ compileKS st 3 p r.box = .ok ds ∧
      ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n := by
  obtain ⟨⟨p, hP, hv, hcf, hl, he, hH⟩, _, _, h, ho⟩ := Lazy.gen_of_envCheckD h
  unfold frontTextS at ht
  split at ht
  · rename_i hf
    split at ht
    · rename_i hc
      split at ht
      · rename_i ds' hrun
        split at ht
        · rename_i txt' htx
          cases ht
          have hcp := compileKS_of_run hv hcf he hrun
          refine ⟨p, hP, hv, hcf, hl, he, hH, hcp, fun n hev => ?_⟩
          obtain ⟨hp, hw⟩ := leanPureS_at st hcfg hP hv hcf he hH
            (machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h) (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc hcp hev
          exact Middle.Inline.Hyd.Route.text_correct hp hw.wcheck htx
        · cases ht
      · cases ht
    · cases ht
  · cases ht

end Middle.Word
