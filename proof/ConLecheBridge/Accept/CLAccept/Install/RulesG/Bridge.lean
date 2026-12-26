import CLAccept.Install.RulesG.Defs
import CLAccept.Install.RulesG.RedBridge
import CLAccept.Install.RulesG.DefEqBridge
import CLAccept.Install.RulesG.InferBridge
import ConLeche.Verify.KnotInduct
import CLAccept.Carve.Install.RulesG.Bridge

/-!
# The bridge from checker runs to derivations

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.Bridge`, which
proves that every accepting run of the checker's entry points yields a derivation in the guarded
relations (`whnfCore_bridge`, `whnf_bridge`, `isDefEqCore_bridge`, `inferTypeCore_bridge`,
`inferTypeIO_bridge`).
-/
