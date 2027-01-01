import Hydropus.Univ.PartialWriter

/-! # Recursion on a list: all premises of `cert_is` (see `PartialRecTest.lean`) -/

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.RecListTest

def len : List Nat → Nat
  | [] => 0
  | _ :: l => Nat.succ (len l)
def pLen : Nat := len [5, 7]

run_elab do premises (← valueOf ``pLen) 2 (.cons ``len .nil) true

end Hydropus.Univ.RecListTest
