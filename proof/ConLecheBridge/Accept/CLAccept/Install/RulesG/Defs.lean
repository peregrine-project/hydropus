import CLAccept.Install.RulesG.Rel
import ConLeche.Kernel.TypeChecker
import CLAccept.Carve.Install.RulesG.Defs

/-!
# The bridge's statements: a run yields a derivation

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.Defs`, which
defines one predicate per entry point of the checker, stating that every accepting run yields a
derivation (`WhnfCoreBridge`, `WhnfBridge`, `DefEqBridge`, `InferBridge`, `InferIOBridge`).
-/
