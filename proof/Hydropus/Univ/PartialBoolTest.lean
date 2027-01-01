import Hydropus.Univ.PartialWriter

/-!
# A recursion with results in `Bool`: all premises of `cert_is`

The emitted `not` names its two results first, where the source has a recursor. The source is converted to the same definitions
(see `PartialRecTest.lean` for the test).
-/

set_option autoImplicit false
set_option linter.auxLemma false

namespace Pm.Metalean.StructSemantics.Cert.Gen.BoolTest

def ev : Nat → Bool
  | 0 => true
  | n + 1 => not (ev n)
def pEv : Nat := match ev 2 with | true => 1 | false => 0

run_elab do premises (← valueOf ``pEv) 1 (.cons ``ev (.cons ``Bool.not (.cons ``pEv.match_1 .nil))) false

end Pm.Metalean.StructSemantics.Cert.Gen.BoolTest
