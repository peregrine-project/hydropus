import Middle.ComposeK.K1FrontM

/-!
# Lean to VeIR, kernel front

The end-to-end statement of the kernel front. The hypotheses are the front precondition, a
successful compilation by the composed compiler, a successful emission with the emitter's module conditions
`EmitRes` and `ParsedOK`, and a source evaluation to `n`. The conclusion (`VeirNum`) is that VeIR's
run of the module returns a value that realises `n`, or the runtime model fails at every fuel.

The statement is given in three forms: without the `casesOn` shape condition
(`lean_veir_correct_statementD`), with `CasesShapeOK p.P` in the precondition
(`lean_veir_correct_statementDC`), and with that condition over the source evaluation `SrcEvalM`
(`lean_veir_correct_statementDCP`). Each is proved from a correctness statement for the front,
taken as a hypothesis.

Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`): a typed source,
a successful run of the pipeline, a source evaluation; `EmitRes` and `ParsedOK` are the emitter's
conditions on the module, which CertiRocq's back end does not have.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf

namespace Middle.ComposeK

/-! ## Over the precondition of `k1PassMD` -/

/-- **The goal statement over the precondition of `k1PassMD`**: the front precondition, a successful
compilation by the composed compiler, a successful emission with `EmitRes` and `ParsedOK`, a source evaluation
to `n`; VeIR's module returns a value realising `n`, or the runtime model fails at every fuel. -/
def lean_veir_correct_statementD : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMNP.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- `lean_veir_correct_statementD` is definitionally the end-to-end statement of the kernel front
without the `casesOn` shape condition. -/
theorem lean_veir_correct_statementD_iff :
    lean_veir_correct_statementD ↔ lean_veir_correct_statement4 := Iff.rfl

/-- **Lean to VeIR, kernel front, from K1's front statement over `frontMD`.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_D (H : EraseProof.Machine.K1_front_statementD) :
    lean_veir_correct_statementD := by
  intro p hF hnat hM hC n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKD_correct H n₀ (p := p) ⟨hF, hnat, hM, hC⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

/-! ## With `CasesShapeOK` -/

/-- **The goal statement with the `casesOn` shape of the program**: `lean_veir_correct_statementD`
with `CasesShapeOK p.P` added to the precondition. -/
def lean_veir_correct_statementDC : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMN.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- **Lean to VeIR, kernel front, from the front statement.**
Counterpart: `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DC (H : K1_frontM_statement) : lean_veir_correct_statementDC := by
  intro p hF hnat hM hC hS n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKC_correct H n₀ (p := p) ⟨hF, hnat, hM, hC, hS⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

/-- **Lean to VeIR, kernel front, from the erasure statement** of `erasePureD` over the pass's
relations, taken as a hypothesis. The source language is `LeanMN` (`SrcEvalMA`). Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DC_of (hE : erasePureD_erasesMR_statement) :
    lean_veir_correct_statementDC :=
  lean_veir_correct_DC (K1_frontM_of hE)

/-! ## Over the source evaluation `SrcEvalM` -/

/-- **The goal statement with `CasesShapeOK`, over `SrcEvalM`**. -/
def lean_veir_correct_statementDCP : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMNP.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- The statement without `CasesShapeOK` implies the one with it (both over `SrcEvalM`). -/
theorem lean_veir_correct_statementDC_of_D (h : lean_veir_correct_statementD) :
    lean_veir_correct_statementDCP :=
  fun p hF hnat hM hC _ => h p hF hnat hM hC

/-- **Lean to VeIR over `SrcEvalM`, from the front statement over `SrcEvalM`.** Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCP (H : K1_frontM_statementP) : lean_veir_correct_statementDCP := by
  intro p hF hnat hM hC hS n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineKCP_correct H n₀ (p := p) ⟨hF, hnat, hM, hC, hS⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

/-- **Lean to VeIR over `SrcEvalM`, from two hypotheses**: the erasure statement and the bridge
from `SrcEvalM` to `SrcEvalMA` at literal results. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
theorem lean_veir_correct_DCP_of (hE : erasePureD_erasesMR_statement)
    (hB : srcEvalM_MA_lit_statement) : lean_veir_correct_statementDCP :=
  lean_veir_correct_DCP (K1_frontM_of_bridge hE hB)

end Middle.ComposeK
