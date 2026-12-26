import LcnfProof.PassBN.Prog3
import LcnfProof.PassBN.FirstOrder3

/-!
#The first-order corollary of the correctness of pass B

`passB_correct_fo'`: the theorem that the end-to-end composition uses. Its hypotheses: the
derivation in λ□env, the success of `passB`, `inputCheck` (decidable, on the source program) and
a first-order result. The λpure program evaluates to the value that every relation `W` relates to
the result.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

/-- **First-order corollary** of `passB_correct3`. -/
theorem passB_correct_fo' {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true)
    (hfo : FOVal v) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W lenv O v w' → w' = w := by
  obtain ⟨n, w, h1, h2⟩ := passB_correct3 h hout hin
  exact ⟨n, w, h1, fun O w' h3 => W_fo_det v hfo h3 h2⟩

end LcnfProof.PassB.N
