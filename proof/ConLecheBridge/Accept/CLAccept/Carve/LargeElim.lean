import Metalean.Syntax.Inductive.LargeElimination

/-!
# Lean's large-elimination flag of an inductive block

`LeanLargeElim I` says that Lean's recursor of the block `I` eliminates into every sort. The module
imports only Metalean.
-/

namespace EraseProof

/-- Lean's recursor of the block eliminates into every sort: the block's sort is never `Prop`, or
the block is a syntactic subsingleton (upstream Metalean's `Inductive.Subsingleton`: one inductive
type, one constructor, no recursive field, no index or no field at level zero, and every ordinary
field's level bounded by the block's level, so that at a level that evaluates to `0` every field
is a proof). This is the rule of the renovated Lean kernel (lean4#14977, lean4#13851; first
release v4.38.0-rc1), which is upstream's `Inductive.LargeElim` up to the order of the disjuncts;
Metalean's translator applies it to Lean's recursors (`translateSpecial`, leanElim mode,
`ML Frontend/Translate.lean:289-291`). The rule of the v4.36 kernel (its C++
function `elim_only_at_universe_zero`: fields that are proofs or bound by an index,
`Ctor.Eligible`) is a different one. -/
def LeanLargeElim {ζ : Metalean.Sigs} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι) : Prop :=
  Metalean.Level.one ≤ I.level ∨ I.Subsingleton

end EraseProof

namespace CLAccept.Carve

export EraseProof (LeanLargeElim)

end CLAccept.Carve
