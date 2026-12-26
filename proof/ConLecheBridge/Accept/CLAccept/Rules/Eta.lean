import CLAccept.Rules.Red
import CLAccept.Levels
import CLAccept.Carve.Rules.Eta

/-!
# η and the shape of functions in Metalean

This module declares nothing of its own. It imports `CLAccept.Carve.Rules.Eta`, which proves
function extensionality for typed functions (`Defeq.eta_ext`) and that a function whose codomain
is a proposition is a proof (`isProof_of_pi`).
-/
