import Middle.RouteRR.Rc0.Front

/-!
# The front half of the compiler theorem, for any emitter

`leanVeirRC_at` and `leanVeirRC_of_frontK` (`Rc0/Front.lean`) without the emitter: from the checks of
a front source, every compilation to λpure evaluates to the value of the Lean program and is well
formed. An emitter with a theorem of the form `PureN.Eval ds n → wcheck ds = true → …` gives a
compiler theorem from this one; `RcB/Front.lean` does it for borrowed parameters.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.RcB

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.RouteRR.Rc0 (pureAt_of_travAt)

/-- **From Lean to λpure at a front program of a source that passes the checks.** -/
theorem leanPure_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∀ {o : Middle.Red.BoxOpts} (n₀ : Nat) (ds : Array (Decl .impure)), compileK4E n₀ p o = .ok ds →
      ∀ n, LeanMN.Eval p n → PureN.Eval ds n ∧ WfPure ds := by
  intro o n₀ ds hcp n hev
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  exact pureAt_of_travAt (travMRStatementFNAt_of_checksC p hOp fun D hD => (by
      rw [hv, hcf, he] at hD
      unfold frontChecksCB at hc
      rw [hD] at hc
      rw [hP, hv, hcf, he]
      exact hc)) hF
    (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM
    (by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1)
    (by rw [hP]; exact casesShapeOK_of_B g2)
    (satSideFR_of_B (by rw [hv, hcf, he]; exact g4)) hcp hev

/-- The two premises on the environment that `frontGen` generates, as a generated environment that passes the two checks. -/
theorem gen_of_front {s : FrontSrc} {k tk k' : Nat} (h : k1EnvCheck k tk k' s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR k' r) k tk s = true) :
    ∃ r : FrontOK s, frontGen k tk s = .ok r ∧ k1EnvB k' r = true ∧
      EraseProof.Machine.Iface2.opTypesR k' r = true := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    exact ⟨r, hr, h, ho⟩
  · cases h

/-- **From Lean to λpure at a generated environment**: `r` is any front program of the source `s` with `FrontHyp`, whatever
generator and fuel gave it; `k'` and `k''` are the fuels of the checks of its environment. -/
theorem leanPure_of_gen {s : FrontSrc} (r : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ {o : Middle.Red.BoxOpts} (n₀ : Nat) (ds : Array (Decl .impure)), compileK4E n₀ p o = .ok ds →
        ∀ n, LeanMN.Eval p n → PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  exact ⟨p, hP, hv, hcf, hl, he, hH, leanPure_at hcfg hP hv hcf he hH
    (machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h)
    (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc⟩

/-- **From Lean to λpure, from the four kernel evaluations of `leanVeir_of_front`.** -/
theorem leanPure_of_frontK {s : FrontSrc} {k tk k' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck k tk k' s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR k' r) k tk s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ {o : Middle.Red.BoxOpts} (n₀ : Nat) (ds : Array (Decl .impure)), compileK4E n₀ p o = .ok ds →
        ∀ n, LeanMN.Eval p n → PureN.Eval ds n ∧ WfPure ds :=
  have ⟨r, _, h, ho⟩ := gen_of_front h ho
  leanPure_of_gen r hcfg h ho hf hc

end Middle.RouteRR.RcB
