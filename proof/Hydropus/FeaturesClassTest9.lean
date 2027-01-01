import Hydropus.FeaturesClass

/-! Programs of `Features.lean` with numerals above 4096 in the types of their constants, or with `Nat.gcd` and `Nat.log2`. The typed environment
reads such a numeral as a compact value. -/

run_cmd Hydropus.FeaturesClass.expectHold true "gcds gcdLog tailCalls chars"
