/-! Programs that compute with an instance of `Decidable` whose proof has a statement by a definition (`Bool.Reflects`). Run by `ProofValueTest.lean`. -/

namespace ProofValue

@[noinline] def sameFin (a b : Fin 7) : Bool := a == b
def finEq : Nat := if sameFin 3 3 then 1 else 0
def finNe : Nat := if sameFin 3 4 then 1 else 0

@[noinline] def sameByte (a b : UInt8) : Bool := a == b
def byteEq : Nat := if sameByte 200 200 then 1 else 0
def byteNe : Nat := if sameByte 200 201 then 1 else 0

end ProofValue

#guard ProofValue.finEq == 1
#guard ProofValue.finNe == 0
#guard ProofValue.byteEq == 1
#guard ProofValue.byteNe == 0
