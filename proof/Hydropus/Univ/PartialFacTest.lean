import Hydropus.Univ.PartialWriter

/-! # `*` in a recursion: all premises of `cert_is` (see `PartialOpsTest.lean`) -/

set_option autoImplicit false

namespace Pm.Metalean.StructSemantics.Cert.Gen.FacTest

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n
def pFac : Nat := fac 3

run_elab do premises (← valueOf ``pFac) 6 (.cons ``fac (.cons ``Nat.mul .nil)) true

end Pm.Metalean.StructSemantics.Cert.Gen.FacTest
