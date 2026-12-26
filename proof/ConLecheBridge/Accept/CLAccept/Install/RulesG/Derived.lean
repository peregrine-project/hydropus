import CLAccept.Install.RulesG.Rel
import CLAccept.Carve.Install.RulesG.Derived

/-!
# The derived rules

Theorems, not constructors: the shapes the bridge lands on at the
checker sites the constructors cover only up to `symm`, `refl` and
`trans` — the right-hand-side variants of the one-sided rules, the
spine congruence from the per-node one, the `Bool.true` shortcut, the
δ continuations, the string-literal arms.  Each names its checker site;
each is proved here, so a proof lane never re-derives one.
-/
