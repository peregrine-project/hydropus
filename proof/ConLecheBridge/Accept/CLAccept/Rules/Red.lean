import CLAccept.Rules.Infer
import CLAccept.Carve.Rules.Red

/-!
# The reduction rules

This module declares nothing of its own. It imports `CLAccept.Carve.Rules.Red`, which proves
subject reduction for reduction rules of the checker (`red_beta`, `red_zeta`, `red_delta`,
`red_appFn`, `red_projArg`).
-/
