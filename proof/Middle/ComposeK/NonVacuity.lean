import Middle.ComposeK.Final
import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst
import Middle.Shrink.Red.Opt

/-!
# The stages after the front as one pass

`tailK4 n₀ o : PassI LBoxN PureN` composes the stages from λ□ to λpure:

* `boxPass o n₀`: recursors that do not use their induction hypotheses become case distinctions (`unrecProg`), then the λ□
  passes M1–M9, with fuel parameter `n₀`, and the optional λ□ passes that `o` selects. Without `o` there are none, and the pass
  compiles as `Middle.Unrec.boxPass n₀`;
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

/-- **The stages after the front**: `unrecProg` and M1–M9 with the optional λ□ passes `o`, the guard of `WfLBE3`, pass B, the chain
guard, P1–P5. -/
def tailK4 (n₀ : Nat) (o : Middle.Red.BoxOpts := .off) : PassI LBoxN PureN :=
  ((((Middle.Red.boxPass o n₀).comp LcnfProof.PassB.N.WfB.guardPass (fun _ h => h)).comp
    passBPass3S guard_passB_side).comp chainGuard passB_chainGuard_side).comp purePassC3
    chainGuard_pure_side

/-- `pipelineK4` is K1 followed by `tailK4` (the composites compile alike). -/
theorem compileK4_eq (n₀ : Nat) (p : FrontProg) (ds : Array (Decl .impure)) :
    compileK4 n₀ p = .ok ds ↔ ∃ L, frontM p = .ok L ∧ (tailK4 n₀).compile L = .ok ds := by
  simp only [compileK4, compileComp_ok]
  constructor
  · rintro ⟨d4, ⟨d3, ⟨d2, ⟨L', ⟨L, h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨L, h0, PassI.comp_compile_ok.mpr ⟨d4, PassI.comp_compile_ok.mpr ⟨d3,
      PassI.comp_compile_ok.mpr ⟨d2, PassI.comp_compile_ok.mpr
        ⟨L', (Middle.Red.boxCompile_off n₀ L).trans h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
  · rintro ⟨L, h0, h⟩
    obtain ⟨d4, h, h5⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨d3, h, h4⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨d2, h, h3⟩ := PassI.comp_compile_ok.mp h
    obtain ⟨L', h1, h2⟩ := PassI.comp_compile_ok.mp h
    exact ⟨d4, ⟨d3, ⟨d2, ⟨L', ⟨L, h0, (Middle.Red.boxCompile_off n₀ L).symm.trans h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

/-- **The optional λ□ passes never make the compiler refuse a program**: what `tailK4` compiles without them, it compiles with every choice of
them. -/
theorem tailK4_accepts {n₀ : Nat} (o : Middle.Red.BoxOpts) {L : LProg} {ds₀ : Array (Decl .impure)}
    (h : (tailK4 n₀).compile L = .ok ds₀) : ∃ ds, (tailK4 n₀ o).compile L = .ok ds := by
  obtain ⟨d4, h, -⟩ := PassI.comp_compile_ok.mp h
  obtain ⟨d3, h, h4⟩ := PassI.comp_compile_ok.mp h
  obtain ⟨d2, h, h3⟩ := PassI.comp_compile_ok.mp h
  obtain ⟨q₀, h1, h2⟩ := PassI.comp_compile_ok.mp h
  have h1 : Middle.Unrec.boxCompile n₀ L = .ok q₀ := (Middle.Red.boxCompile_off n₀ L).symm.trans h1
  obtain ⟨hw, rfl⟩ := LcnfProof.PassB.N.WfB.guardCompile_ok h2
  have h3 : passBCompile d2 = .ok d3 := h3
  have hb : Middle.Red.backOK d2 = true := by
    unfold Middle.Red.backOK
    rw [h3]
    exact (chainGuardCompile_ok h4).1
  have hb' := Middle.Red.optBox_backOK (o := o) (n := n₀) hb
  unfold Middle.Red.backOK at hb'
  split at hb'
  · rename_i ds hds
    refine ⟨m4Ds ds, PassI.comp_compile_ok.mpr ⟨ds, PassI.comp_compile_ok.mpr ⟨ds, PassI.comp_compile_ok.mpr
      ⟨Middle.Red.optBox o n₀ d2, PassI.comp_compile_ok.mpr ⟨Middle.Red.optBox o n₀ d2, ?_, ?_⟩, hds⟩, ?_⟩, rfl⟩⟩
    · show Middle.Red.boxCompile o n₀ L = .ok _
      unfold Middle.Red.boxCompile
      rw [h1]
      rfl
    · show LcnfProof.PassB.N.WfB.guardCompile _ = .ok _
      simp [LcnfProof.PassB.N.WfB.guardCompile, Middle.Red.optBox_wfE3B hw]
    · show chainGuardCompile ds = .ok ds
      simp [chainGuardCompile, hb']
  · cases hb'

end Middle.ComposeK
