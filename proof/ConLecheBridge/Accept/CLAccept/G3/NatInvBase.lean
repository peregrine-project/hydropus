import CLAccept.Extend
import CLAccept.Carve.G3.NatInvBase

/-!
# The literal invariant along environment steps

This module declares nothing of its own. It imports `CLAccept.Carve.G3.NatInvBase`, which defines
the invariant `NatInv` (`NatLitB`, and `Nat.zero` is stored only together with `Nat` and
`Nat.succ`) and proves its preservation by steps of the environment (`NatLitB.extend`).
-/
