import ConLeche.Kernel.CoreDefs
import ConLeche.Rules.Rel
import CLAccept.Carve.Install.RulesG.Rel

/-!
# A relational description of the core checker, with the η guard

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.Rel`, which
defines the relations `Red`, `DefEq` and `Infer` in the namespace `ConLeche.RulesG`: con-leche's
relations, with a guard on the premise of the structure-η rescue.
-/
