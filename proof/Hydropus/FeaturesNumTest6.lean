import Hydropus.FeaturesNum

/-! The number of the source term for programs of `FeaturesClassTest9`. Not for `tailCalls`: it is in the class, but its number needs a million
steps of a recursion on `Nat`, more than the evaluation can do. -/

run_cmd Hydropus.FeaturesClass.expectNum "gcds gcdLog chars"
