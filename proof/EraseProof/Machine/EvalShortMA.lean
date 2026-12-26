import EraseProof.Machine.CasesIotaFieldsA

/-!
# Evaluation of short spines under `SrcEvalMA`

`eval_shortMA`: a spine of a constant other than `Nat.zero`, `Nat.succ` with fewer arguments than its
arity evaluates to its η-expansion only.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

theorem eval_shortMA (hT : TableOK σ) {c : Name} {us : List Level} {as : List Lean.Expr}
    {w : Lean.Expr} {ar : Nat} (h : SrcEvalMA σ C (mkAppN (.const c us) as.toArray) w)
    (har : specialArity σ c = some ar) (hlt : as.length < ar) (hz : c ≠ ``Nat.zero)
    (hsu : c ≠ ``Nat.succ) : σ.etaSpine? c us as = some w := by
  rcases evalMA_spine_inv h har hlt.le (kernelOp_none_of_arity hT har) hz hsu with h | ⟨cv, vs, hc, hlen, -⟩ |
    ⟨iv, hiv, hl⟩ | ⟨qv, hqv, hq⟩ | ⟨rv, hrv, hl⟩
  · exact h
  · rw [show specialArity σ c = some (cv.numParams + cv.numFields) by
      unfold specialArity; rw [hc]] at har
    cases har
    omega
  · rw [SimCases.specialArity_casesOn hiv] at har
    cases har
    omega
  · rw [show specialArity σ c = quotEvalArity qv.kind by unfold specialArity; rw [hqv], hq] at har
    cases har
    omega
  · simp only [specialArity, hrv, Option.some.injEq] at har
    omega

end EraseProof.Machine
