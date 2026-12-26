import Middle.ComposeK.Iface15.Runs

/-!
# The compiler theorem with a value, as a statement about a source

`LeanVeirValue s n₀ n` names the conclusion of `leanVeir_value` (`Iface15/Values.lean`): the program of
the front source `s` evaluates to `n` in Lean, the compiler succeeds on it, and the emitted VeIR program
computes `n` or the runtime model fails, under three conditions on the emitted text. The theorems at
concrete programs are stated with it.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.Machine.NV
open AsmNat Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf
open Middle.ComposeK (compileK4E)

namespace Middle.ComposeK.Iface16

open Middle.ComposeK.Iface15

/-- **Lean to VeIR at the source `s` with the value `n`**: there is a front program `p` with the source's
declarations, configuration and main term, it evaluates to `n` in Lean, the compiler gives an LCNF
program `ds` for it, and whenever the emitter's program for `ds` satisfies the three conditions on the
emitted text, it evaluates in VeIR to the number `n` or the runtime model fails (`VeirNum`). Counterpart:
CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
def LeanVeirValue (s : FrontSrc) (n₀ n : Nat) : Prop :=
  ∃ (p : FrontProg) (ds : Array (Decl .impure)), p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧
    p.lps = [] ∧ p.e = s.e ∧ FrontHyp p ∧ LeanMN.Eval p n ∧ runKE n₀ s = some ds ∧
    compileK4E n₀ p = .ok ds ∧
    ∀ (l : Nat) (q : VProgN), emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ rt, VeirNum rt l ds q n

end Middle.ComposeK.Iface16
