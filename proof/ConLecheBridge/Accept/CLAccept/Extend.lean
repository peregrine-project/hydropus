import CLAccept.Main
import CLAccept.LevelInst
import CLAccept.Carve.Extend

/-!
# Extending the environment correspondence by a definition

The Metalean environment grows by one entry `.def t e` for each accepted definition, where `t`
and `e` translate the declared type and value at the declaration's level parameters; the binding
sends the new name to the new head and the old names to their heads mapped along the signature
prefix (`CBinds.map`). `envCorr_defn`: the correspondence holds for the extended environments,
for every level-parameter list, given the typing of the type and the value (which `check_closed`
supplies from the checker's runs, `Accept.lean`).
-/
