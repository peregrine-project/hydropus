import CLAccept.Rules.Certs
import CLAccept.G3.Lit
import CLAccept.G3.ProofFast
import CLAccept.Carve.Open

/-!
# The rules taken as hypotheses

This module declares nothing of its own. It imports `CLAccept.Carve.Open`, which defines the
structure `Open`: one field for each rule of `ConLeche.RulesG` that the translation takes as a
hypothesis, stated as an implication between the statements about translations.
-/
