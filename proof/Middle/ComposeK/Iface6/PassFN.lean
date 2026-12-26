import Middle.ComposeK.Iface5.FinalFN
import EraseProof.Machine.Iface6.SuccEta

/-!
# Lean to VeIR over the compiler composed with the η-expansion pass

`etaSuccProg p t'` is the program `p` with every declaration's value and the main term passed
through `etaSucc` (`EraseProof/Machine/Iface6/SuccEta.lean`), with the translation `t'` of the
passed main term. `lean_veir_correct_statementDCLEAN_pass` is the end-to-end statement of the
`.machine` front for the passed program, without the premise `SuccLamOK`, which the pass
establishes (`succLamOK_etaSucc`): `lean_veir_correct_DCLEAN_pass` derives it from the end-to-end
statement with that premise. Its premises (`FrontHyp`, `LeanMN.Eval`, …) are about the passed program; relating
them to the original program's (the typing of the η-expanded terms, the evaluation's
preservation) is open.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`); the pass has
none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E)

namespace Middle.ComposeK.Iface6

open Middle.ComposeK.Iface5 EraseProof.Machine.Iface6

/-- **The program after the η-expansion pass**: the declarations' values and the main term passed
through `etaSucc`, with a translation `t'` of the passed main term. Counterpart: none. -/
def etaSuccProg (p : FrontProg) (t' : Metalean.Expr p.ζ p.lps.length 0) : FrontProg :=
  { p with P := p.P.map etaSuccCI, e := etaSucc p.e, t := t' }

/-- **Lean to VeIR over the compiler composed with the pass, without `SuccLamOK`**: the
end-to-end statement of the `.machine` front at the passed program, whose premise `SuccLamOK` holds
by the pass. Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
def lean_veir_correct_statementDCLEAN_pass : Prop :=
  ∀ (p : FrontProg) (t' : Metalean.Expr p.ζ p.lps.length 0),
    FrontHyp (etaSuccProg p t') → p.cfg.nat = .machine → p.cfg.extern = .preferAxiom →
    EraseProof.Machine.MachineSrc (etaSuccProg p t').E (etaSuccProg p t').B
      (etaSuccProg p t').lps (etaSuccProg p t').σ →
    EraseProof.Machine.CollectMHyp (etaSuccProg p t').P p.view p.cfg →
    CasesShapeOK (etaSuccProg p t').P → SatSideFR (etaSuccProg p t') →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ (etaSuccProg p t') = .ok ds → emitCompileN ds = .ok q → EmitRes l q →
      ParsedOK q → ∀ n, LeanMN.Eval (etaSuccProg p t') n → ∀ rt, VeirNum rt l ds q n

/-- **The end-to-end statement gives the one over the pass**: `SuccLamOK` of the passed program is
`succLamOK_etaSucc`. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass (H : lean_veir_correct_statementDCLEAN) :
    lean_veir_correct_statementDCLEAN_pass :=
  fun p t' hF hnat hext hM hC hS hSS =>
    H (etaSuccProg p t') hF hnat hext hM hC hS (succLamOK_etaSucc p.P p.e) hSS

/-- **Over the pass, from the open step**: the end-to-end statement from the open step, composed
with `lean_veir_correct_DCLEAN_pass`. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCLEAN_pass_of_travFN (H : TravMRStatementFN) :
    lean_veir_correct_statementDCLEAN_pass :=
  lean_veir_correct_DCLEAN_pass (lean_veir_correct_DCLEAN_of_travFN H)

end Middle.ComposeK.Iface6
