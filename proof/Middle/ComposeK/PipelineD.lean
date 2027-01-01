import Middle.ComposeK.Final
import Pipeline.Spec.StatementsD

/-!
# The kernel front over the corrected interface

The pinned compiler `Pipeline.Spec.frontM` runs
`erasePureD`, the eraser that declares the `.machine` prelude (the axioms of `natMachineDeps` and
the inductive `Bool`). Two compositions of the kernel front to λpure:

* `pipelineKD H n₀ : PassI LeanMNP PureN` is

  `k1PassMD H ≫ boxPass n₀ ≫ guardPass ≫ passBPass3S ≫ chainGuard ≫ purePassC3`

  with `H : K1_front_statementD` (the front statement over `frontMD`, source language
  `LeanMNP`); its precondition is `K1Pre`.
* `pipelineKC H n₀ : PassI LeanMN PureN` is the same chain from `k1PassD H`, where `H` is the
  front statement whose precondition adds `CasesShapeOK p.P`, over the pinned source language
  `LeanMN` (`SrcEvalMA`). `pipelineKCP H n₀ : PassI LeanMNP PureN` is the chain from
  the K1 pass of `H`, where `H` is that front statement over the source evaluation `SrcEvalM`.

Pass B enters as `passBPass3S` (`Guard.lean`): `passBPass3` with the same compiler and its
postcondition strengthened to `PassBPost3`, the precondition of `chainGuard`.

| stage | `pre` | `post` |
|---|---|---|
| `k1PassMD H` | `FrontHyp ∧ nat = .machine ∧ MachineSrc ∧ CollectMHyp` | `WfLB` |
| `k1PassD H` | the same `∧ CasesShapeOK` | `WfLB` |
| `boxPass n₀` (`unrecProg`, M1–M9) | `WfLB` | `WfLB` |
| `guardPass` | `WfLB` | `WfLBE3` |
| `passBPass3S` (B) | `WfLBE3` | `PassBPost3` |
| `chainGuard` | `PassBPost3` | `PureChainPre3` |
| `purePassC3` (P1–P5) | `PureChainPre3` | `WfPure` |

Every side condition `post → pre` is the identity. Since `frontM` is `frontMD` by definition
(`frontM_eq_frontMD`), both compositions have the same compiler
(`pipelineKD_compile`, `pipelineKC_compile`), and `K1_front_statementD` implies the front
statement over `SrcEvalM` (`K1_frontM_of_D`).

Counterpart: CertiRocq's vertical composition `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`) and the pipeline of `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open Middle.M4

namespace Middle.ComposeK

/-! ## The side conditions at K1 -/

theorem k1D_m4_side (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat) :
    ∀ q, (EraseProof.Machine.k1PassMD H).post q → (Middle.Unrec.boxPass n₀).pre q :=
  fun _ h => h

theorem k1C_m4_side (H : K1_frontM_statement) (n₀ : Nat) :
    ∀ q, (k1PassD H).post q → (Middle.Unrec.boxPass n₀).pre q :=
  fun _ h => h

/-- **`K1_front_statementD` gives the front statement with `CasesShapeOK` in the precondition**
(its own precondition is weaker by `CasesShapeOK`). -/
theorem K1_frontM_of_D (H : EraseProof.Machine.K1_front_statementD) : K1_frontM_statementP :=
  K1_frontM_of'' (EraseProof.Machine.K1_front_statement''_iff.mpr H)

/-! ## The composition over `k1PassMD` -/

/-- **The kernel front's pipeline to λpure over the corrected interface**: K1 over `frontMD`
(`k1PassMD`), the λ□ passes M1–M9, the guard of `WfLBE3`, pass B, the chain guard, P1–P5.
Counterpart: `correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKD (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat) : PassI LeanMNP PureN :=
  (((((EraseProof.Machine.k1PassMD H).comp (Middle.Unrec.boxPass n₀) (k1D_m4_side H n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side

theorem pipelineKD_pre (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat) (p : FrontProg) :
    (pipelineKD H n₀).pre p ↔ (FrontHyp p ∧ p.cfg.nat = .machine ∧
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg) := Iff.rfl

theorem pipelineKD_post (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat)
    (ds : Array (Decl .impure)) : (pipelineKD H n₀).post ds ↔ WfPure ds := Iff.rfl

/-- The compiler of `pipelineKD` is the compiler of the chain (`frontMD` is the pinned `frontM`). -/
theorem pipelineKD_compile (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat)
    (p : FrontProg) : (pipelineKD H n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineKD`**: a program that the pipeline compiles evaluates in λpure to
the source's number, and the output satisfies `WfPure`. Counterpart: `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`). -/
theorem pipelineKD_correct (H : EraseProof.Machine.K1_front_statementD) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKD H n₀).pre p)
    (hc : (pipelineKD H n₀).compile p = .ok ds) (hv : LeanMNP.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKD H n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKD H n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

/-! ## The composition over `k1PassD` (precondition with `CasesShapeOK`) -/

/-- **The kernel front's pipeline from the K1 pass `k1PassD`** (precondition with
`CasesShapeOK`). Counterpart: `correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKC (H : K1_frontM_statement) (n₀ : Nat) : PassI LeanMN PureN :=
  ((((((k1PassD H).comp (Middle.Unrec.boxPass n₀) (k1C_m4_side H n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side)

theorem pipelineKC_pre (H : K1_frontM_statement) (n₀ : Nat) (p : FrontProg) :
    (pipelineKC H n₀).pre p ↔ (FrontHyp p ∧ p.cfg.nat = .machine ∧
      EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
      EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P) := Iff.rfl

theorem pipelineKC_post (H : K1_frontM_statement) (n₀ : Nat)
    (ds : Array (Decl .impure)) : (pipelineKC H n₀).post ds ↔ WfPure ds := Iff.rfl

/-- The compiler of `pipelineKC` is the compiler of the chain. -/
theorem pipelineKC_compile (H : K1_frontM_statement) (n₀ : Nat) (p : FrontProg) :
    (pipelineKC H n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineKC`**. Counterpart: `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`). -/
theorem pipelineKC_correct (H : K1_frontM_statement) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKC H n₀).pre p)
    (hc : (pipelineKC H n₀).compile p = .ok ds) (hv : LeanMN.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKC H n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKC H n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

/-! ## The composition over the K1 pass for source language `LeanMNP` -/

theorem k1CP_m4_side (H : K1_frontM_statementP) (n₀ : Nat) :
    ∀ q, (k1PassDP H).post q → (Middle.Unrec.boxPass n₀).pre q :=
  fun _ h => h

/-- **`pipelineKC` over `LeanMNP`** (`SrcEvalM`): the chain from the K1 pass of `H`. Counterpart:
`correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`). -/
def pipelineKCP (H : K1_frontM_statementP) (n₀ : Nat) : PassI LeanMNP PureN :=
  ((((((k1PassDP H).comp (Middle.Unrec.boxPass n₀) (k1CP_m4_side H n₀)).comp
    LcnfProof.PassB.N.WfB.guardPass (m4_guard_side n₀)).comp passBPass3S guard_passB_side).comp
    chainGuard passB_chainGuard_side).comp purePassC3 chainGuard_pure_side)

/-- The compiler of `pipelineKCP` is the compiler of the chain. -/
theorem pipelineKCP_compile (H : K1_frontM_statementP) (n₀ : Nat) (p : FrontProg) :
    (pipelineKCP H n₀).compile p = compileK4 n₀ p := rfl

/-- **Correctness of `pipelineKCP`**. Counterpart: `correct_rel_compose`
(`LambdaANF/toplevel_theorems.v:901`). -/
theorem pipelineKCP_correct (H : K1_frontM_statementP) (n₀ : Nat)
    {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineKCP H n₀).pre p)
    (hc : (pipelineKCP H n₀).compile p = .ok ds) (hv : LeanMNP.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKCP H n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKCP H n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₅, -, ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩ := hR
    exact e₆.trans (e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁))))
  subst e
  exact ⟨hm, hwf⟩

end Middle.ComposeK
