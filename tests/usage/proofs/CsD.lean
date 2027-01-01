module
import CsA
/-! The module with the `@[csimp]` theorem is imported privately. -/
public def hides (n : Nat) : Nat := usesF n
