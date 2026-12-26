import Middle.ComposeK.Iface10.ChainV
import Middle.ComposeK.Iface9.InstT

/-!
# The bundle at `QR` on programs with a `Bool.rec` spine

The check at `QF` fails on `k1ops 2` (`frontChecksT_ops_false`): the value of `Bool.and` has a
`Bool.rec` head, outside `QF`. At `QR` (the recursors in the simple shape admitted):

* `frontChecksVB`, `travMRStatementFNAt_of_frontV`: the checks of `NRPremisesV` and of `hdd` at
  the closures of a front source, and the open step from them;
* `frontChecksV_ops`: the check holds on `k1ops 2` (kernel evaluation), so
  `TravMRStatementFNAt` holds at every front program of `opsS`
  (`travMRStatementFNAt_ops`); `CollectMHyp` fails on that program (`not_collectMHyp_ops`), so
  the statement holds there vacuously;
* `andS`: the program of a test function `b : Nat → Bool` (which declares `natMachineDeps`) with
  the main term `b 2`, where `b 2 = Nat.beq (k1nvOps 2) 5 && Nat.ble 1 2`, whose closure holds `Bool.and` and its
  `Bool.rec` spine: the check at `QF` fails there (`frontChecksT_and_false`), the check at `QR`
  holds (`frontChecksV_and`), and so do `CollectMHyp`, `CasesShapeOK` and
  `SatSideFR` (`frontEnd_and`). `lean_veir_and`: the end-to-end statement at every front program
  of `andS` with `FrontHyp` and `MachineSrc`, every other premise discharged;
* `nrPremisesV_bleN`, `lean_veir_bleN_V`: the bundle at `QR` is satisfiable, and the end-to-end
  statement through the chain at `QR` holds with every premise discharged at the program
  that evaluates `Nat.ble 1 2`.

Counterpart: none (test programs).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)

namespace Middle.ComposeK.Iface10

open Middle.ComposeK.Iface9 (TravMRStatementFNAt LeanVeirAt leanVeirAt_of_travAt frontEndB
  frontChecksTB frontChecksT_bleN frontEnd_bleN)
open Middle.ComposeK.Iface5 Middle.ComposeK.Iface6 Middle.ComposeK.Iface7 Middle.ComposeK.Iface8
open EraseProof.Machine.Iface7 EraseProof.Machine.Iface9 EraseProof.Machine.Iface10

/-- The checks of `NRPremisesV` and of `hdd` at the closures of a front source. -/
def frontChecksVB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => checksVUB s.P D s.view s.cfg s.e
  | .error _ => false

/-- **The open step at a program from the check at its front source.** Counterpart: none. -/
theorem travMRStatementFNAt_of_frontV {s : FrontSrc} (h : frontChecksVB s = true) (p : FrontProg)
    (hP : p.P = s.P) (hv : p.view = s.view) (hc : p.cfg = s.cfg) (he : p.e = s.e) :
    TravMRStatementFNAt p :=
  travMRStatementFNAt_of_checksV p fun decls hcd => by
    have hD : collectDepsMachine s.view s.cfg s.e = .ok decls := by
      rw [← hv, ← hc, ← he]; exact hcd
    unfold frontChecksVB at h
    rw [hD] at h
    rw [hP, hv, hc, he]
    exact h

set_option maxHeartbeats 0 in
/-- **The checks at `QR` on the closures of `k1ops 2`** (kernel evaluation): the value of
`Bool.and`, `fun x y => Bool.rec (fun _ => Bool) false y x`, is in `QR` (`Bool.rec` passes
`recSimpleB`). Counterpart: none. -/
theorem frontChecksV_ops : frontChecksVB opsS = true := by decide +kernel

/-- **The open step at every front program of `k1ops 2`**. `CollectMHyp` fails on its program
(the closure of `k1ops` lacks `Nat.shiftLeft` and `Nat.sub`), so it holds there vacuously.
Counterpart: none. -/
theorem travMRStatementFNAt_ops (p : FrontProg) (hP : p.P = opsS.P) (hv : p.view = opsS.view)
    (hc : p.cfg = opsS.cfg) (he : p.e = opsS.e) : TravMRStatementFNAt p :=
  travMRStatementFNAt_of_frontV frontChecksV_ops p hP hv hc he

set_option maxHeartbeats 0 in
/-- **`CollectMHyp` fails on the program `opsS` of `k1ops 2`** (kernel evaluation): its declarations
lack `Nat.shiftLeft` and `Nat.sub`, which `CollectMHyp` asks. The open step at its programs
(`travMRStatementFNAt_ops`) holds vacuously. Counterpart: none. -/
theorem not_collectMHyp_ops : ¬ EraseProof.Machine.CollectMHyp opsS.P opsS.view opsS.cfg := by
  rw [← collectMHyp_iff]
  decide +kernel

/-- **The program of the Boolean test function with the main term applying it to `2`**: its closure
holds the test function, `Bool.and` (`&&`) with its `Bool.rec` spine, `k1nvOps` and the `Nat.ble` test
function. -/
def andS : FrontSrc :=
  ⟨nvbP_names, viewOf nvbP_decls nvbP_ext nvbP_inl, cfgK,
    .app (.const ``k1nvBRoot List.nil) (.lit (.natVal 2))⟩

set_option maxHeartbeats 0 in
/-- **The check at `QF` fails on `andS`** (kernel evaluation): `Bool.and`'s value is outside `QF`.
Counterpart: none. -/
theorem frontChecksT_and_false : frontChecksTB andS = false := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The checks at `QR` on the closures of `andS`** (kernel evaluation). Counterpart: none. -/
theorem frontChecksV_and : frontChecksVB andS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **`CollectMHyp`, `CasesShapeOK` and `SatSideFR` on `andS`** (kernel evaluation).
Counterpart: none. -/
theorem frontEnd_and : frontEndB andS = true := by decide +kernel

/-- **Lean to VeIR at the front programs of `andS`**: at every front program whose declarations,
view, configuration and main term are those of `andS` and which has `FrontHyp` and `MachineSrc`,
every compilation to VeIR computes the number the Lean program evaluates to; every other premise
of the end-to-end statement is discharged (`frontChecksV_and`, `frontEnd_and`). Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_and (p : FrontProg) (hP : p.P = andS.P) (hv : p.view = andS.view)
    (hc : p.cfg = andS.cfg) (he : p.e = andS.e) (hF : FrontHyp p)
    (hM : MachineSrc p.E p.B p.lps p.σ) :
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n := by
  have hk := frontEnd_and
  simp only [frontEndB, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h4⟩ := hk
  have hat := leanVeirAt_of_travAt p (travMRStatementFNAt_of_frontV frontChecksV_and p hP hv hc he)
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

/-- The check at `QF` at a front source gives the check at `QR` (`checksVB_of_checksTB`).
Counterpart: none. -/
theorem frontChecksVB_of_T {s : FrontSrc} (h : frontChecksTB s = true) : frontChecksVB s = true := by
  unfold frontChecksTB at h
  unfold frontChecksVB
  split at h
  · rename_i D hD
    rw [hD]
    simp only [Bool.and_eq_true] at h
    simp only [checksVUB, Bool.and_eq_true]
    exact ⟨checksVB_of_checksTB h.1, h.2⟩
  · cases h

/-- **`NRPremisesV` is satisfiable**: at every closure of the front source that evaluates
`Nat.ble 1 2` (from the check at `QF` on that source). Counterpart: none. -/
theorem nrPremisesV_bleN {D : List ConstantInfo}
    (hD : collectDepsMachine bleS'.view bleS'.cfg bleS'.e = .ok D) :
    NRPremisesV bleS'.P D bleS'.view bleS'.cfg bleS'.e := by
  have h := frontChecksVB_of_T frontChecksT_bleN
  unfold frontChecksVB at h
  rw [hD] at h
  simp only [checksVUB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun hd => absurd hd (not_decOpIn_of_B h.2), h.1⟩

/-- **Lean to VeIR at the program that evaluates `Nat.ble 1 2`, through the chain at `QR`**, every premise
discharged, with the front statement from `travMRStatementFNAt_of_frontV`: the chain at `QR` has a
satisfied instance. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem lean_veir_bleN_V :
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
  have hat := leanVeirAt_of_travAt p
    (travMRStatementFNAt_of_frontV (frontChecksVB_of_T frontChecksT_bleN) p hP hv hc he)
  exact hat hF (by rw [hc]; rfl) (by rw [hc]; rfl) hM
    (by rw [hP, hv, hc]; exact collectMHyp_iff.1 h1) (by rw [hP]; exact casesShapeOK_of_B h2)
    (satSideFR_of_B (by rw [hv, hc, he]; exact h4))

/-- **`NRPremisesV` is satisfiable at the closures of `andS`** (`frontChecksV_and`), a
closure whose read values have a `Bool.rec` spine. Counterpart: none. -/
theorem nrPremisesV_and {D : List ConstantInfo}
    (hD : collectDepsMachine andS.view andS.cfg andS.e = .ok D) :
    NRPremisesV andS.P D andS.view andS.cfg andS.e := by
  have h := frontChecksV_and
  unfold frontChecksVB at h
  rw [hD] at h
  simp only [checksVUB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun hd => absurd hd (not_decOpIn_of_B h.2), h.1⟩

end Middle.ComposeK.Iface10
