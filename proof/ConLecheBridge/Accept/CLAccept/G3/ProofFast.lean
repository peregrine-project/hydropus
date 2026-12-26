import CLAccept.Rules.DefEq
import CLAccept.Rules.Eta
import ConLeche.Verify.PropReadInst
import CLAccept.Carve.G3.ProofFast

/-!
# con-leche's syntactic proof test

This module declares nothing of its own. It imports `CLAccept.Carve.G3.ProofFast`, which proves
that two terms classified as proofs by con-leche's syntactic test are convertible
(`defeq_proofFast_ml`), under the hypothesis `ProofHeads` on the constant and free-variable heads.
-/
