import CLAccept.Ind.ExtendEntry
import CLAccept.Accept
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockShapeInv
import CLAccept.Carve.Ind.Install

/-!
# What an accepted inductive block installs (con-leche side)

This module declares nothing of its own. It imports `CLAccept.Carve.Ind.Install`, which proves
that an accepted block conses new constants, none of them a definition, in front of the old ones
(`NewConst`, `declBlockRun_cons`), and that each member's type former has con-leche derivations
(`blockRun_formers`).
-/
