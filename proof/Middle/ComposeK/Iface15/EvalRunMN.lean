import Middle.ComposeK.Iface15.EvalMA
import Pipeline.Spec.Statements

/-!
# The source value of a front program by a run of the kernel

The compiler theorems have the premise `LeanMN.Eval p n`: the main term of the front program `p`
evaluates to the literal `n`. `leanMN_eval_of_run` gives this premise from a run of the evaluator
`evalMA`, a decidable equation that the kernel checks. The evaluator is run without the oracle for
the constructors of types with recursive fields (`noOrc`).
-/

open Lean Erasure EraseProof EraseProof.Machine Pipeline Pipeline.Spec

namespace Middle.ComposeK.Iface15

/-- **A run without the oracle is an evaluation of every front program with the source's
declarations.** -/
theorem leanMN_eval_of_run {p : FrontProg} {fuel n : Nat}
    (h : runsTo (evalMA (evalEnvOf p.view p.cfg p.P) noOrc fuel p.e) n = true) : LeanMN.Eval p n :=
  ⟨_, evalMA_sound _ noOrc _ (fun _ _ _ _ _ _ h => nomatch h) fuel p.e _ (runsTo_some h), rfl⟩

end Middle.ComposeK.Iface15
