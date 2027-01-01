/-!
# The test program of the general erasure relation, as Lean source

`add` is defined by pattern matching with a structural recursion, as a user writes it; `prog` uses
numerals, that is, the class `OfNat`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Ex

def add (m : Nat) : Nat → Nat
  | 0 => m
  | n + 1 => (add m n).succ

def prog : Nat := add 2 3

end NaturalModel.E4.Gen.Ex
