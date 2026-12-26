import CLAccept.Statement
import CLAccept.Proj.PEq
import CLAccept.Carve.Kit

/-!
# The lemmas the rule modules share

The context correspondence under a new binder (`CtxOK.snoc`), the translation of closed terms at
any depth (`TrX.closed`), and the elimination of the proof disjunct of `ConvOK`: at a known type
equality by Metalean's proof irrelevance (`ConvOK.typed`), and for types, which are never proofs
(`ConvOK.ofSort`). Every Metalean fact is a lemma of Metalean's metatheory (`Defeq.uniqTy`,
`TypeEq.sort_uniq`, `TypeEq.sort_inj`).
-/
