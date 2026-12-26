import Middle.ComposeK.Final
import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst

/-!
# The stages after the front as one pass

`tailK4 n₀ : PassI LBoxN PureN` composes the stages from λ□ to λpure:

* `m4Pass n₀`: the λ□ passes M1–M9, with fuel parameter `n₀`;
* `guardPass`: the check of `WfLBE3`;
* `passBPass3S`: pass B, from λ□ to λpure;
* `chainGuard`: the five decidable checks that P1–P5 need;
* `purePassC3`: the λpure passes P1–P5.

Its precondition is `WfLB` of the λ□ program and its postcondition `WfPure` of the λpure program.

Counterpart: the composition of CertiRocq's passes in `Compiler/pipeline_correctness.v`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.ComposeK

/-- **The stages after the front**: M1–M9, the guard of `WfLBE3`, pass B, the chain
guard, P1–P5. -/
def tailK4 (n₀ : Nat) : PassI LBoxN PureN :=
  ((((Middle.LBoxWf.m4Pass n₀).comp LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp
    passBPass3S guard_passB_side).comp chainGuard passB_chainGuard_side).comp purePassC3
    chainGuard_pure_side

/-- `pipelineK4` is K1 followed by `tailK4` (the composites compile alike). -/
theorem compileK4_eq (n₀ : Nat) (p : FrontProg) (ds : Array (Decl .impure)) :
    compileK4 n₀ p = .ok ds ↔ ∃ L, frontM p = .ok L ∧ (tailK4 n₀).compile L = .ok ds := by
  simp only [compileK4, compileComp_ok]
  constructor
  · rintro ⟨d4, ⟨d3, ⟨d2, ⟨L', ⟨L, h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨L, h0, PassI.comp_compile_ok.mpr ⟨d4, PassI.comp_compile_ok.mpr ⟨d3,
      PassI.comp_compile_ok.mpr ⟨d2, PassI.comp_compile_ok.mpr ⟨L', h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
  · rintro ⟨L, h0, h⟩
    obtain ⟨d4, h, h5⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨d3, h, h4⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨d2, h, h3⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨L', h1, h2⟩ := PassI.comp_compile_ok.mp h
    exact ⟨d4, ⟨d3, ⟨d2, ⟨L', ⟨L, h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

end Middle.ComposeK
