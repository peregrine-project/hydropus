module
/-! A `@[csimp]` theorem that is local to a section of an imported module. -/
@[expose] public def csF (n : Nat) : Nat := n + 1
@[expose] public def csG (n : Nat) : Nat := n + 50
public theorem csEq : @csF = @csG := sorry
section
attribute [local csimp] csEq
@[expose] public def usesF (n : Nat) : Nat := csF n
end
@[expose] public def privF (n : Nat) : Nat := n + 1
@[expose] public def privG (n : Nat) : Nat := n + 50
/-- The theorem is private. -/
theorem privEq : @privF = @privG := sorry
section
attribute [local csimp] privEq
@[expose] public def usesPriv (n : Nat) : Nat := privF n
end
