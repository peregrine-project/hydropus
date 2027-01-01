import Middle.ComposeK.Guard
import Middle.Shrink.Unrec.Pass
import EraseProof.Machine.CollectMProof

/-!
# The conditions between the stages from λ□ to λpure

The stages after the front are composed in this order. Each is a pass with a precondition `pre` and a
postcondition `post`:

| stage | `pre` | `post` |
|---|---|---|
| `boxPass n₀` (`unrecProg`, M1–M9) | `WfLB` | `WfLB` |
| `guardPass` | `WfLB` | `WfLBE3` |
| `passBPass3S` (B) | `WfLBE3` | `PassBPost3` |
| `chainGuard` | `PassBPost3` | `PureChainPre3` |
| `purePassC3` (P1–P5) | `PureChainPre3` | `WfPure` |

To compose two stages, the postcondition of the first must imply the precondition of the second. Here
the two are the same proposition each time. This file proves the conditions around `guardPass`
(`m4_guard_side`, `guard_passB_side`); those around `chainGuard` are in `Guard.lean`.

Counterpart: CertiRocq's vertical composition `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`) and the pipeline of CertiRocq's `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4

namespace Middle.ComposeK

/-! ## The side conditions -/

theorem k1_m4_side (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat) :
    ∀ q, (EraseProof.Machine.k1PassM'' hK).post q → (Middle.Unrec.boxPass n₀).pre q :=
  fun _ h => h

theorem m4_guard_side (n₀ : Nat) :
    ∀ q, (Middle.Unrec.boxPass n₀).post q → LcnfProof.PassB.N.WfB.guardPass.pre q :=
  fun _ h => h

theorem guard_passB_side :
    ∀ q, LcnfProof.PassB.N.WfB.guardPass.post q → passBPass3S.pre q :=
  fun _ h => h

/-- **The kernel front's pipeline to λpure from the proved instances**: K1 (`k1PassM''`), the λ□
passes M1–M9, the guard of `WfLBE3`, pass B, the chain guard, P1–P5. -/
def pipelineK4 (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat) : PassI LeanMNP PureN :=
  (((((EraseProof.Machine.k1PassM'' hK).comp (Middle.Unrec.boxPass n₀) (k1_m4_side hK n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side

theorem pipelineK4_pre (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat) (p : FrontProg) :
    (pipelineK4 hK n₀).pre p ↔ (FrontHyp p ∧ p.cfg.nat = .machine ∧
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg) := Iff.rfl

theorem pipelineK4_post (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat)
    (ds : Array (Decl .impure)) : (pipelineK4 hK n₀).post ds ↔ WfPure ds := Iff.rfl

/-- The compiler of `pipelineK4`, unfolded: the front, M1–M9, the guard, pass B, the chain guard,
P1–P5. -/
def compileK4 (n₀ : Nat) (p : FrontProg) :=
  compileComp (compileComp (compileComp (compileComp (compileComp frontM (Middle.Unrec.boxCompile n₀))
    LcnfProof.PassB.N.WfB.guardCompile) passBCompile) chainGuardCompile) pureCompile p

theorem pipelineK4_compile (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat)
    (p : FrontProg) : (pipelineK4 hK n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineK4`**: a program that the pipeline compiles evaluates in λpure to
the source's number, and the output satisfies `WfPure`. -/
theorem pipelineK4_correct (hK : EraseProof.Machine.K1_front_statement'') (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineK4 hK n₀).pre p)
    (hc : (pipelineK4 hK n₀).compile p = .ok ds) (hv : LeanMNP.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineK4 hK n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineK4 hK n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

end Middle.ComposeK
