import Hydropus.Command

/-!
# Test: a program with `Char` has the correctness theorem

Run from `proof/Middle` after `lake build Hydropus.Command`: `lake env lean ../../tests/usage/EntryCharTest.lean`. The typed environment has to accept
`Char.ofNatAux`, whose proof compares `2 ^ 32` with its numeral.
-/

namespace EntryCharTest

def pick (b : Bool) : Char := if b then 'a' else 'b'
def codes : Nat := (pick true).toNat + (pick false).toNat

/-- info: 195 -/
#guard_msgs in #eval codes
/-- info: 195 -/
#guard_msgs (info, drop warning) in #hydropus run codes with { checked := true }
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate codes

end EntryCharTest
