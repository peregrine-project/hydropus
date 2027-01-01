import Hydropus.Univ.PartialWriter

/-!
# A list as the result of a recursion: all premises of `cert_is`

The parameters of the constructors of a list are read from its type (see `PartialRecTest.lean` for the test).
-/

set_option autoImplicit false

namespace Pm.Metalean.StructSemantics.Cert.Gen.AppTest

def app : List Nat → List Nat → List Nat
  | .nil, l => l
  | .cons x k, l => .cons x (app k l)
def len : List Nat → Nat
  | .nil => 0
  | .cons _ l => .succ (len l)
def pApp : Nat := len (app (.cons 1 .nil) .nil)

run_elab do premises (← valueOf ``pApp) 1 (.cons ``len (.cons ``app .nil)) true

end Pm.Metalean.StructSemantics.Cert.Gen.AppTest
