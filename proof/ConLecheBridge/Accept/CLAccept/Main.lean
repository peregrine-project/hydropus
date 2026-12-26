import CLAccept.Open
import CLAccept.Carve.Main

/-!
# The translation of derivations

This module declares nothing of its own. It imports `CLAccept.Carve.Main`, which proves by mutual
recursion that con-leche derivations give statements about their Metalean translations, under an
environment correspondence and the hypotheses `Open` (`red_ml`, `defeq_ml`, `infer_ml`,
`check_closed`).
-/
