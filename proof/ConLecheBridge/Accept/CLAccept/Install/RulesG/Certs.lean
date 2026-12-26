import CLAccept.Install.RulesG.Defs
import CLAccept.Install.RulesG.Derived
import ConLeche.Verify.InferLemmas
import CLAccept.Carve.Install.RulesG.Certs

/-!
# The certificate bridges

This module declares nothing of its own. It imports `CLAccept.Carve.Install.RulesG.Certs`, which
bridges the helpers that several bodies of the checker call, among them the telescope certificate,
the list comparison, the proof-irrelevance tests and η (`iotaCertsFull_bridge`,
`defEqList_bridge`, `proofIrrel_bridge`, `etaCert_bridge`).
-/
