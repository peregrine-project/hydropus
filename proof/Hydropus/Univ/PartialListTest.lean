import Hydropus.Univ.PartialWriter

/-! # The sum of a list: all premises of `cert_is` (see `PartialOpsTest.lean`) -/

set_option autoImplicit false

namespace Pm.Metalean.StructSemantics.Cert.Gen.ListTest

def sum : List Nat → Nat
  | .nil => 0
  | .cons x l => x + sum l
def pSum : Nat := sum (.cons 2 .nil)

run_elab do premises (← valueOf ``pSum) 2 (.cons ``sum .nil) true

end Pm.Metalean.StructSemantics.Cert.Gen.ListTest
