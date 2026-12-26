import CLAccept.Install.RulesG.Defs
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InferIOLemmas
import CLAccept.Carve.Install.RulesG.InferBridge

/-!
# The inference bridges

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.InferBridge`,
which bridges the full-grade and infer-only bodies of type inference over a record whose slots are
bridged (`inferBody_bridge`, `inferBodyIO_bridge`).
-/
