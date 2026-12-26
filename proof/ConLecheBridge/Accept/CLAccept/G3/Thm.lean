import CLAccept.Accept
import CLAccept.Ind.ExtendEntry
import CLAccept.Ind.Heads
import CLAccept.Carve.G3.Thm

/-!
# The con-leche side of the step for theorems

This module declares nothing of its own. It imports `CLAccept.Carve.G3.Thm`, which proves the step
for an accepted theorem, read by Metalean as an opaque constant (`thmRun_derivs`,
`accept_thm_step`, `envCorr_thm`).
-/
