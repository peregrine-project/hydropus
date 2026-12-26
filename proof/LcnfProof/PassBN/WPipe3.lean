import LcnfProof.PassBN.WCallee
import LcnfProof.PassBN.WPipe

/-!
# Pass B as a pass with invariants

`passBPass3`: pass B with the precondition `WfLBE3` and the postcondition `WfPure`, without a
hypothesis. It is `passBPassD` (`WWrap.lean`), whose hypothesis `B_chk_decls_statement` is proved by
`B_chk_decls` (`WCallee.lean`).

Counterpart: CertiRocq's composition of the per-pass `correct_rel` theorems
(`LambdaANF/toplevel_theorems.v`).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB.Callee

/-- **Pass B as a pass with invariants**: `pre := WfLBE3`, `post := WfPure`, no hypothesis. -/
def passBPass3 : PassI LBoxN PureN := passBPassD B_chk_decls

theorem passBPass3_pre : passBPass3.pre = WfLBE3 := rfl

theorem passBPass3_post : passBPass3.post = fun ds => WfPure ds := rfl

/-- **The kernel front's pipeline to λpure** (K1, `m4Pass`, the guard, pass B, P1–P5), without
the hypothesis on pass B's code. -/
def pipelineK3 (hK : K1_statement) (hP : P_statement) (n₀ : Nat) : PassI LeanMN PureN :=
  pipelineKD hK B_chk_decls hP n₀

/-- **Correctness of `pipelineK3`**: a program that the pipeline compiles evaluates in λpure to
the source's number, and the output satisfies `WfPure`. -/
theorem pipelineK3_correct (hK : K1_statement) (hP : P_statement) (n₀ : Nat) {p : FrontProg}
    {ds : Array (Decl .impure)} {n : Nat} (hp : (pipelineK3 hK hP n₀).pre p)
    (hc : (pipelineK3 hK hP n₀).compile p = .ok ds) (hv : LeanMN.Eval p n) :
    PureN.Eval ds n ∧ WfPure ds :=
  pipelineKD_correct hK B_chk_decls hP n₀ hp hc hv

end LcnfProof.PassB.N.WfB.Callee
