import Hydropus.Univ.PartialWriter

/-!
# `+` in a recursion: all premises of `cert_is`

The emitted term has `HAdd.hAdd` at an instance, and `OfNat.ofNat` for the literals. The rule `run` replaces the closed parts by their values (see
`PartialRecTest.lean` for the test). `PartialFacTest.lean` is the same for `*`.
-/

set_option autoImplicit false

namespace Pm.Metalean.StructSemantics.Cert.Gen.OpsTest

def dbl : Nat → Nat
  | 0 => 0
  | n + 1 => dbl n + 2
def pDbl : Nat := dbl 1

run_elab do premises (← valueOf ``pDbl) 2 (.cons ``dbl .nil) true

end Pm.Metalean.StructSemantics.Cert.Gen.OpsTest
