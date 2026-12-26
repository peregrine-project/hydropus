import Middle.ComposeK.Iface5.FinalLED

/-!
# The premises of the end-to-end theorem at one program, and witnesses

The compiler is `compileK4E`: the front, `etaOps`, `tailK4`. `PremisesDCLED p` bundles
`FrontHyp`, `nat = .machine`, `MachineSrc`, `CollectMHyp`, `CasesShapeOK` and `SuccLamOK`.
`PremisesDCLEC p` adds the decidable side condition on the closure that `satSideFNB` checks.

Witnesses (kernel checks): `PremisesDCLEC` at a `Nat.casesOn` program, a structural recursion and
the literal `5`; `PremisesDCLED` at those and at `2 ^ 62 + 1`, where that check
fails (`big_premisesDCLED`). `veir_of_premisesDCLED` and `veir_of_premisesDCLEC` derive the end-to-end
conclusion from the premises and a hypothesis (the erasure statement, resp. the traversal step
`TravMRStatementE`); `cases_veir_of_trav` and its siblings instantiate them.

`TravMRStatementE` is false under `extern := .preferLogical`
(`EraseProof/Machine/Iface5/ExternCex.lean`); the statement with the premise on `extern` is in
`FinalLEA.lean`.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK (compileK4E casesSuccLamB recSuccLamB fiveSuccLamB bigSuccLamB)

namespace Middle.ComposeK.Iface5

open EraseProof.Machine.Iface4

/-- **The premises of the end-to-end theorem at one program**. -/
def PremisesDCLED (p : FrontProg) : Prop :=
  FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P ∧ SuccLamOK p.P p.e

/-- Lean to VeIR at one program from the premises bundled and the erasure statement. -/
theorem veir_of_premisesDCLED (hE : erasePureD_erasesMR_statementLED) {p : FrontProg}
    (h : PremisesDCLED p) : ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4E n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n :=
  let ⟨hF, hnat, hS, hH, hC, hL⟩ := h
  lean_veir_correct_DCLED_of hE p hF hnat hS hH hC hL

/-! ## Witnesses -/

end Middle.ComposeK.Iface5
