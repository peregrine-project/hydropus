import Middle.ComposeK.Iface15.ChainC
import Middle.RouteRR.Rc0.Emit

/-!
# The compiler theorem for a module that frees its memory

The route of `leanVeir_of_front` with the reference-counted emitter `compileProgRC` in place of the
never-freeing one (`Emit.lean`). The front, the λ□ passes, pass B and the λpure passes are used
unchanged.

* `pure_of_front`, `pureAt_of_travAt`: the front half: a λpure run and `WfPure`.
* `leanVeirRC_at`: the theorem at a given front program.
* `leanVeirRC_of_frontK`, `leanVeirRC_of_front`: **from Lean to VeIR**.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.RouteRR.Rc0

section Front

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps
open Middle.ComposeK Middle.ComposeK.Iface5 Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- From the front's output to λpure, with the well-formedness of the λpure program. -/
theorem pure_of_front {p : FrontProg} {n₀ n : Nat} {o : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hF : ∀ L, frontM p = .ok L → WfLBN L ∧ OpsDeclP L ∧ (LeanMN.Eval p n → LBoxN.Eval L n))
    (hc : compileK4E n₀ p o = .ok ds) (hv : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨L, hL, hds⟩ := compileK4E_ok hc
  obtain ⟨hwn, hod, hev⟩ := hF L hL
  have hwq : WfLB (etaOps L) := etaOps_wfLB_decl hwn hod
  obtain ⟨m, hm, hR⟩ := (tailK4 n₀ o).correct hwq hds (etaOps_firstOrder hwn (hev hv))
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  exact ⟨e ▸ hm, (tailK4 n₀ o).wf hwq hds⟩

/-- `leanVeirAt_of_travAt` without the emitter. -/
theorem pureAt_of_travAt {p : FrontProg} (H : TravMRStatementFNAt p) (hF : FrontHyp p)
    (hnat : p.cfg.nat = .machine) (hext : p.cfg.extern = .preferAxiom)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ)
    (hC : EraseProof.Machine.CollectMHyp p.P p.view p.cfg) (hS : CasesShapeOK p.P)
    (hSS : SatSideFR p) {n₀ n : Nat} {o : Middle.Red.BoxOpts} {ds : Array (Decl .impure)}
    (hc : compileK4E n₀ p o = .ok ds) (hv : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  refine pure_of_front (fun L hL' => ?_) hc hv
  obtain ⟨⟨hw, hod⟩, hev⟩ := k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hC hS
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
        H hF hnat hext hM hC hS decls pr inl hcd (hSS decls hcd) hep
      have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hSS decls hcd)) hF.he her hcl
        hen hres hml.rgood hnl
      exact ⟨lenv, tb, rfl, her, hdeps, hcl,
        ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩) hL'
  exact ⟨hw, hod, hev n⟩

/-- **The theorem at a front program of a source that passes the checks** (`leanVeir_at` with the
counted emitter). -/
theorem leanVeirRC_at {s : FrontSrc} {p : FrontProg} (hcfg : s.cfg = cfgK) (hP : p.P = s.P)
    (hv : p.view = s.view) (hcf : p.cfg = s.cfg) (he : p.e = s.e) (hF : FrontHyp p)
    (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ) (hOp : OpTypes p.E p.B)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgRC),
      compileK4E n₀ p = .ok ds → rcCheck0 ds = true → emitCompileRC0 ds = .ok q →
      rcGate0 ds q = true → EmitResRC l q → RunCost ds < 2 ^ 32 →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumRC0 rt l ds q n := by
  intro n₀ l ds q hcp hk hq hg hres hcost n hev rt
  simp only [frontEndB, Bool.and_eq_true] at hf
  obtain ⟨⟨g1, g2⟩, g4⟩ := hf
  obtain ⟨hpure, hwf⟩ := pureAt_of_travAt (travMRStatementFNAt_of_checksC p hOp fun D hD => (by
      rw [hv, hcf, he] at hD
      unfold frontChecksCB at hc
      rw [hD] at hc
      rw [hP, hv, hcf, he]
      exact hc)) hF
    (by rw [hcf, hcfg]; rfl) (by rw [hcf, hcfg]; rfl) hM
    (by rw [hP, hv, hcf]; exact collectMHyp_iff.1 g1)
    (by rw [hP]; exact casesShapeOK_of_B g2)
    (satSideFR_of_B (by rw [hv, hcf, he]; exact g4)) hcp hev
  exact veirNumRC0_of_pure rt hpure hwf.wcheck hk hq hg hres hcost

/-- **The compiler theorem for a module that frees its memory**, with the fuels of the checks of the
environment as parameters (`k`, `tk`, `k'`).

Hypotheses on the front source `s`, as in `leanVeir_of_frontK`: the configuration is `cfgK` (`hcfg`); the
environment type checks and declares `Nat`, `Bool` and the kernel's operations on `Nat` as in Lean (`h`);
`Nat.beq` and `Nat.sub` have their usual types (`ho`); the conditions on the declarations hold (`hf`); the
declarations that the main term uses pass the checks of the correctness proof of erasure (`hc`).

Conclusion: there is a typed program `p` with the data of `s` such that the following holds. Suppose the
compiler gives a λpure program `ds` that passes the check `rcCheck0`, the emitter with reference counts gives a
module `q` that passes the check `rcGate0`, the start memory with heap limit `l` lies below `2 ^ 64`, and the
run creates fewer than `2 ^ 32` references. If Lean evaluates `p` to `n`, then for every allocator and
release function `rt` the VeIR run of `q` returns `n` and frees every heap object that it allocated, or the
model of the run fails at every fuel and level. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`), whose garbage collector has a specification of its own. -/
theorem leanVeirRC_of_frontK {s : FrontSrc} {k tk k' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck k tk k' s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR k' r) k tk s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgRC),
        compileK4E n₀ p = .ok ds → rcCheck0 ds = true → emitCompileRC0 ds = .ok q →
        rcGate0 ds q = true → EmitResRC l q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumRC0 rt l ds q n := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    exact ⟨p, hP, hv, hcf, hl, he, hH, leanVeirRC_at hcfg hP hv hcf he hH
      (machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h)
      (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hc⟩
  · cases h

/-- **The compiler theorem for a module that frees its memory**: `leanVeirRC_of_frontK` with all fuels `300`.

Hypotheses on the front source `s`: the configuration is `cfgK`; the environment type checks and declares
`Nat`, `Bool` and the kernel's operations on `Nat` as in Lean; `Nat.beq` and `Nat.sub` have their usual types; the
conditions on the declarations hold; the declarations that the main term uses pass the checks of the
correctness proof of erasure. Conclusion: a typed program `p` with the data of `s` exists. If compiler and
emitter succeed on it with the checks `rcCheck0` and `rcGate0`, the start memory lies below `2 ^ 64`, the run
creates fewer than `2 ^ 32` references, and Lean evaluates `p` to `n`, then the VeIR run returns `n` and frees
every heap object that it allocated, or the model of the run fails at every fuel and level. -/
theorem leanVeirRC_of_front {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    (hf : frontEndB s = true) (hc : frontChecksCB s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgRC),
        compileK4E n₀ p = .ok ds → rcCheck0 ds = true → emitCompileRC0 ds = .ok q →
        rcGate0 ds q = true → EmitResRC l q → RunCost ds < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNumRC0 rt l ds q n :=
  leanVeirRC_of_frontK hcfg h ho hf hc

end Front

end Middle.RouteRR.Rc0
