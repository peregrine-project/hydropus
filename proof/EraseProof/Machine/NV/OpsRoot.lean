/-!
# The operations that every test program declares

`CollectMHyp` asks the program to declare `natMachineDeps` (`Nat.add`, `Nat.shiftLeft`, `Nat.beq`, `Nat.sub`, `Bool`).
The root of a test program mentions them by `k1nvOps`. In a file of its own, so that a program does not import the checks of
the programs of `Progs.lean`.

Counterpart: none (test programs).
-/

namespace EraseProof.Machine.NV

/-- The four operations of `natMachineDeps` on `n`: `(n + 1) <<< 1 - 1`. -/
def k1nvOps (n : Nat) : Nat := Nat.sub (Nat.shiftLeft (Nat.add n 1) 1) 1

end EraseProof.Machine.NV
