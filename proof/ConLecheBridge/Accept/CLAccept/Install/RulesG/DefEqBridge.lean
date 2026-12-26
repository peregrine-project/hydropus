import CLAccept.Install.RulesG.Defs
import ConLeche.Verify.Rules.DefEqStepInv
import CLAccept.Install.RulesG.Certs
import CLAccept.Install.RulesG.RedBridge
import CLAccept.Install.RulesG.Derived
import CLAccept.Carve.Install.RulesG.DefEqBridge

/-!
# The definitional-equality bridge

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.DefEqBridge`,
which bridges the checker's definitional-equality body over a record whose slots are bridged
(`defeqBody_bridge`).
-/
