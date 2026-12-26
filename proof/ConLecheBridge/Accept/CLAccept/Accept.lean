import CLAccept.Extend
import CLAccept.G3.NatInvBase
import CLAccept.Install.RulesG.Bridge
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
import CLAccept.Carve.Accept

/-!
# Acceptance of definitions by con-leche yields Metalean typing derivations

This module declares nothing of its own. It imports `CLAccept.Carve.Accept`, which proves that an
accepting run over definitions gives a Metalean environment that is well formed and corresponds to
the checker's environment (`accept_defn_step`, `accept_defs`, `accept_program`).
-/
