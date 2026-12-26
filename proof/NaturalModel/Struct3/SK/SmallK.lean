import MetaleanExt.StructSemantics.NonVacuity

/-!
# Small types whose codes take the block and the arguments of the tree type

`SmallModelK M` extends Metalean's `SmallModel M` by a code of every small tree type
`Block.Tree E M H I us pv x` that may depend on the block (`E`, `H`, `I`) and on the arguments
`us`, `pv`, `x`, not only on the type. The files of this directory restate Metalean's block
interpretation (`IndBlock` … `IndIndep`, `BlockInterp`) over it, with `S.code` replaced by
`S.codeK`; the statements and proofs are otherwise those of Metalean.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

/-- **Small types with codes chosen per block and per tree arguments.** -/
structure SmallModelK (M : StructModel.{w}) extends SmallModel M where
  codeK : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {x : IdxSet M ι} {k : Nat},
    Small k (Block.Tree E M H I us pv x) → M.U (k + 1)
  codeKEquiv : ∀ {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj} {x : IdxSet M ι} {k : Nat}
    (h : Small k (Block.Tree E M H I us pv x)), M.El (codeK h) ≃ Block.Tree E M H I us pv x

end NaturalModel.Struct3.SK
