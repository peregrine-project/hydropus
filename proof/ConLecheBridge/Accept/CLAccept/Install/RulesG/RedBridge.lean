import CLAccept.Install.RulesG.Defs
import CLAccept.Install.RulesG.Certs
import CLAccept.Install.RulesG.Derived
import ConLeche.Verify.InferLemmas
import CLAccept.Install.RulesG.MajorInv
import CLAccept.Carve.Install.RulesG.RedBridge

/-!
# The reduction bridges

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.RedBridge`,
which bridges the `whnfCore` and `whnf` bodies of the checker over a record whose slots are
bridged (`whnfCoreBody_bridge`, `whnfBody_bridge`).
-/
