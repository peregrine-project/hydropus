import Hydropus.Univ.PartialWriter

/-! # Recursion with an accumulator: all premises of `cert_is` (see `PartialRecTest.lean`) -/

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.RecAccTest

def acc : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => acc n (Nat.succ a)
def pAcc : Nat := acc 2 1

run_elab do premises (← valueOf ``pAcc) 3 (.cons ``acc .nil) true

end Hydropus.Univ.RecAccTest
