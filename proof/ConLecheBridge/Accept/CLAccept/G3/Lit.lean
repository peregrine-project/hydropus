import CLAccept.Rules.DefEq
import CLAccept.Rules.Red
import CLAccept.Carve.G3.Lit

/-!
# The literal rules

This module declares nothing of its own. It imports `CLAccept.Carve.G3.Lit`: under the invariant
`NatLitB` (a bound `Nat` literal is definitionally equal to the translation of its constructor
form), the literal rules of the checker's relations hold for the translations (`red_natLit_ml`,
`red_natSucc_ml`, `defeq_natZero_ml`, `defeq_natSucc_ml`, `red_strLit_ml`).
-/
