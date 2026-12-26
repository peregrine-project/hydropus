import Middle.ComposeK.Iface9.InstT
import EraseProof.Machine.NV.EnvBle

/-!
# Lean to VeIR at one program

`LeanVeirAt p` is the end-to-end statement at the front program `p`: under the premises on the program,
when the compiler and the emitter succeed and the emitted text satisfies `EmitRes` and `ParsedOK`, the
VeIR program computes the number that the Lean program evaluates to, in the sense of `VeirNum`.

* `leanVeirAt_of_travAt`: `LeanVeirAt p` from the front statement `TravMRStatementFNAt p`;
* `frontEndB`: the checks of the premises `CollectMHyp`, `CasesShapeOK` and `SatSideFR` at a front source;
  `frontEndB_of_succLam`: a source that passes these checks and `succLamOKB` passes `frontEndB`.

Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.EtaOps (OpsDeclP)
open Middle.ComposeK (compileK4E)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Middle.ComposeK.Iface9

open Middle.ComposeK.Iface5

/-- **The end-to-end statement at one program**: Lean to VeIR under the premises on the program, the runs
of the compiler and the emitter, and the conditions `EmitRes` and `ParsedOK` on the emitted text. -/
abbrev LeanVeirAt (p : FrontProg) : Prop :=
  FrontHyp p → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
    SatSideFR p →∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- `LeanVeirAt` at every program gives the end-to-end statement, which has the premise `SuccLamOK` more. -/
theorem lean_veir_correct_statementDCLEAN_of_at (H : ∀ p, LeanVeirAt p) :
    lean_veir_correct_statementDCLEAN :=
  fun p hF hnat hext hM hC hS _ => H p hF hnat hext hM hC hS

/-- **The end-to-end statement at a program from the front statement at it.** Counterpart:
CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_travAt (p : FrontProg) (H : TravMRStatementFNAt p) : LeanVeirAt p := by
  intro hF hnat hext hM hC hS hSS n₀ l ds q hc hq hl hpo n hv rt
  refine veirNum_of_front (fun L hL' => ?_) hc hq hl hpo hv rt
  obtain ⟨⟨hw, hod⟩, hev⟩ := k1_front_of (Q := fun q => WfLBN q ∧ OpsDeclP q) hF hM hC hS
    (fun decls pr inl hcd hep => by
      obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hen, hres, hnl⟩ :=
        H hF hnat hext hM hC hS decls pr inl hcd (hSS decls hcd) hep
      have hw := wfLBN_of_entriesMR_noLimbs (realisedAxV_of_B (hSS decls hcd)) hF.he her hcl
        hen hres hml.rgood hnl
      exact ⟨lenv, tb, rfl, her, hdeps, hcl,
        ⟨hw, opsDeclP_of_entriesMR hw.axNoBody hdeps hen⟩, hml⟩) hL'
  exact ⟨hw, hod, hev n⟩

/-- The checks of the bundle `NRPremisesT` and of `hdd` (`decOpsB`) at a closure. -/
def checksUB (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Bool :=
  checksTB P decls view cfg e && !EraseProof.Machine.Iface7.decOpsB decls

/-- **The open step at every program whose closures pass the check** (`NRPremisesT` from
`checksUB`). Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem travMRStatementFNAt_of_checks (p : FrontProg)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksUB p.P decls p.view p.cfg p.e = true) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_premisesT p fun _ _ _ _ _ _ decls hcd _ _ _ _ _ _ => by
    have hk := h decls hcd
    simp only [checksUB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨fun hd => absurd hd (EraseProof.Machine.Iface7.not_decOpIn_of_B hk.2), hk.1⟩

/-- **Lean to VeIR at every program whose closures pass the check**: the end-to-end statement at
a program with a decidable condition on its closures in place of the open step. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem leanVeirAt_of_checks (p : FrontProg)
    (h : ∀ decls, collectDepsMachine p.view p.cfg p.e = .ok decls →
      checksUB p.P decls p.view p.cfg p.e = true) : LeanVeirAt p :=
  leanVeirAt_of_travAt p (travMRStatementFNAt_of_checks p h)

/-- The checks of the end-to-end statement's premises `CollectMHyp`, `CasesShapeOK` and `SatSideFR` at a
front source. -/
def frontEndB (s : FrontSrc) : Bool :=
  collectMHypB s.P s.view s.cfg && casesShapeB s.P && satSideFRB s.view s.cfg s.e

/-- **A source that passes the checks with the condition `succLamOKB` on every declaration passes `frontEndB`**:
the check without this condition accepts every program that the check with it accepts. -/
theorem frontEndB_of_succLam {s : FrontSrc}
    (h : (collectMHypB s.P s.view s.cfg && casesShapeB s.P && succLamOKB s.P s.e &&
      satSideFRB s.view s.cfg s.e) = true) : frontEndB s = true := by
  simp only [frontEndB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

/-- **`CollectMHyp` fails on the closure of `Nat.ble 1 2`** (kernel evaluation): the
closure lacks `Nat.add`, `Nat.shiftLeft`, `Nat.beq` and `Nat.sub`, which `CollectMHyp` asks. The
open step at that program (`travMRStatementFNAt_ble`) holds vacuously. Counterpart: none. -/
theorem not_collectMHyp_ble : ¬ EraseProof.Machine.CollectMHyp bleS.P bleS.view bleS.cfg := by
  rw [← collectMHyp_iff]
  decide +kernel

open EraseProof.Machine.NV in
set_option maxHeartbeats 0 in
/-- **The checks of `NRPremisesT` on the closures of `k1nvBRoot 2`** (kernel evaluation).
Counterpart: none. -/
theorem frontChecksT_bleN : frontChecksTB bleS' = true := by decide +kernel

open EraseProof.Machine.NV in
set_option maxHeartbeats 0 in
/-- **The checks of the end-to-end statement's remaining premises on `k1nvBRoot 2`** (kernel
evaluation). Counterpart: none. -/
theorem frontEnd_bleN : frontEndB bleS' = true := by decide +kernel

open EraseProof.Machine.NV in
/-- **Lean to VeIR at the program of `k1nvBRoot 2 = Nat.beq (k1nvOps 2) 5 && Nat.ble 1 2`**, every
premise discharged: a front program whose declarations, view, configuration and main term are
those of `bleS'`, with `FrontHyp`, at which every compilation to VeIR computes the number the Lean
program evaluates to. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_bleN :
    ∃ p : FrontProg, p.P = bleS'.P ∧ p.view = bleS'.view ∧ p.cfg = bleS'.cfg ∧ p.lps = [] ∧
      p.e = bleS'.e ∧ FrontHyp p ∧
      ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
        compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
        ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  obtain ⟨p, hP, hv, hc, hl, he, hF, hM⟩ := frontHyp_machineSrc_of_check bleEnvB
  have hk := frontEnd_bleN
  simp only [frontEndB, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h4⟩ := hk
  refine ⟨p, hP, hv, hc, hl, he, hF, ?_⟩
  have hat := leanVeirAt_of_travAt p (travMRStatementFNAt_of_front frontChecksT_bleN p hP hv hc he)
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

end Middle.ComposeK.Iface9
