import Hydropus.Univ.PartialWriter

/-!
# A recursive program: all premises of `cert_is`

The compiler emits a structural recursion as a fixpoint. The certificate keeps the constant of the function, and its tree has the rules `fix` and
`rcall`. The premises are evaluated by compiled code, as in `PartialWriterTest.lean`. The programs with an accumulator and with a list are in
`PartialRecAccTest.lean` and `PartialRecListTest.lean`, so that they are tested at the same time.
-/

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.RecTest

def down : Nat → Nat
  | 0 => 0
  | n + 1 => down n
def pDown : Nat := down 2

run_elab do premises (← valueOf ``pDown) 0 (.cons ``down .nil) false

end Hydropus.Univ.RecTest
