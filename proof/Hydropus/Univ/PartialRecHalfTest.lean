import Hydropus.Univ.PartialWriter

/-! # A call two constructors down, in a nested `match`: all premises of `cert_is` (see `PartialRecTest.lean`) -/

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.RecHalfTest

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => Nat.succ (half n)
def pHalf : Nat := half 3

run_elab do premises (← valueOf ``pHalf) 1 (.cons ``half .nil) true

end Hydropus.Univ.RecHalfTest
