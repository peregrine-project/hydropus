import Hydropus.Univ.PartialWriter
import Hydropus.Univ.PartialTreeTest

/-!
# Programs with their number: all premises of `cert_is`

Each program is `i` by an accepted derivation in the bound, and the compiler gives a module, so `cert_is` says that the module returns `i`. The premises
are evaluated by compiled code, not by the kernel. The certificates are written here by a program that is not verified. For each program the
number `i + 1` and the changed certificates are refused.
-/

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.WriterTest

/-- The identity at 2. -/
def pId : Nat := (fun x => x) 2
/-- A kept constant with a body, at 2. -/
def pKeep : Nat := TreeTest.keep 2
/-- **`x + x` at 2 is 4.** -/
def pPlus : Nat := (fun x => x + x) 2

run_elab do premises (← valueOf ``pId) 2 .nil false
run_elab do premises (← valueOf ``pKeep) 2 (.cons ``TreeTest.keep .nil) false
run_elab do premises (← valueOf ``pPlus) 4 .nil true

end Hydropus.Univ.WriterTest
