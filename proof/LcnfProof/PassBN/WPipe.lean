import LcnfProof.PassBN.WInst
import Middle.LBoxWf.Compose

/-!
# The guard before pass B

The passes on λ□ establish `WfLB`; pass B requires the stronger precondition `WfLBE3`
(`WfBC3.lean`). The conditions of `WfLBE3` beyond `WfLB` are decidable: `opsB`, `sizeEB`, `fmtB` and
`selfB`. `wfE3B` computes them, and `guardCompile` returns a program unchanged if they hold and
fails otherwise. `guardPass` is this check as a pass with the precondition `WfLB` and the
postcondition `WfLBE3`.

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-- The decidable conditions of `WfLBE3` beyond `WfLB`. -/
def wfE3B (p : LProg) : Bool := opsB p.1 p.2 && sizeEB p.1 p.2 && fmtB p.1 p.2 && selfB p.1 p.2

theorem wfLBE3_of_wfE3B {p : LProg} (hp : WfLB p) (h : wfE3B p = true) : WfLBE3 p := by
  simp only [wfE3B, Bool.and_eq_true] at h
  exact ⟨⟨⟨hp, h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- The guard: the identity on λ□ programs that satisfy `wfE3B`, an error otherwise. -/
def guardCompile (p : LProg) : Except Unit LProg := if wfE3B p then .ok p else .error ()

theorem guardCompile_ok {p q : LProg} (h : guardCompile p = .ok q) : wfE3B p = true ∧ q = p := by
  unfold guardCompile at h
  by_cases hb : wfE3B p = true
  · simp only [hb, ↓reduceIte, Except.ok.injEq] at h
    exact ⟨hb, h.symm⟩
  · simp [hb] at h

/-- The guard as a pass with invariants: `pre := WfLB`, `post := WfLBE3`. -/
def guardPass : PassI LBoxN LBoxN where
  Err := Unit
  compile := guardCompile
  pre := WfLB
  post := WfLBE3
  Rel _ n m := m = n
  wf := by
    intro p q hp hq
    obtain ⟨hb, rfl⟩ := guardCompile_ok hq
    exact wfLBE3_of_wfE3B hp hb
  correct := by
    intro p q n _ hq hv
    obtain ⟨-, rfl⟩ := guardCompile_ok hq
    exact ⟨n, hv, rfl⟩

/-- **The kernel front's pipeline up to λpure with the corrected pass B**: K1, `m4Pass`, the
guard, `passBPassD H`, P1–P5. -/
def pipelineKD (hK : K1_statement) (H : B_chk_decls_statement) (hP : P_statement) (n₀ : Nat) :
    PassI LeanMN PureN :=
  ((((k1Pass hK).comp (Middle.LBoxWf.m4Pass n₀) fun _ h => h).comp guardPass fun _ h => h).comp
    (passBPassD H) fun _ h => h).comp (purePass hP) fun _ h => h

/-- **Correctness of `pipelineKD`**: a program that the pipeline compiles evaluates in λpure to
the source's number, and the output satisfies `WfPure`. -/
theorem pipelineKD_correct (hK : K1_statement) (H : B_chk_decls_statement) (hP : P_statement)
    (n₀ : Nat) {p : FrontProg} {ds : Array (Decl .impure)} {n : Nat}
    (hp : (pipelineKD hK H hP n₀).pre p) (hc : (pipelineKD hK H hP n₀).compile p = .ok ds)
    (hv : LeanMN.Eval p n) : PureN.Eval ds n ∧ WfPure ds := by
  obtain ⟨m, hm, hR⟩ := (pipelineKD hK H hP n₀).correct hp hc hv
  have hwf : WfPure ds := (pipelineKD hK H hP n₀).wf hp hc
  have e : m = n := by
    obtain ⟨_, u₄, -, ⟨_, u₃, -, ⟨_, u₂, -, ⟨_, u₁, -, e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩ := hR
    exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))
  subst e
  exact ⟨hm, hwf⟩

/-- The guard passes on the three instances of `WfLBE3`. -/
theorem wfE3B_instances :
    wfE3B (AsmNat.NonVacuity.L1, AsmNat.NonVacuity.T1) = true ∧
      wfE3B (Instance.LR3, Instance.TR3) = true ∧
      wfE3B (AsmNat.NonVacuity.LC, AsmNat.NonVacuity.TC) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end LcnfProof.PassB.N.WfB
