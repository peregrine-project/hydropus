import Hydropus.Univ.PartialRawCert
import NaturalModel.Er.Gen.MachAccTest

/-! All premises of `cert_correct` on `keep 2`, for the kept constant `keep` with a body, evaluated by compiled code, not by the kernel. The
certificate has 17 rule instances; an unverified program wrote it. Changed certificates are refused. -/

open Lean Erasure EraseProof NaturalModel.E4.Gen.Mach GenMachTest Hydropus Hydropus.Univ
open Pm.NaturalModel.E4.Gen (RawCert)

namespace Hydropus.Univ.TreeTest

/-- A constant that the compiler keeps, with its body. -/
def keep (x : Nat) : Nat := x

/-- The certificate for `keep 2`. `Nat` is at the position 7 and `keep` at the position 43; 129 is
the level `imax 1 1`. -/
def keepCert : RawCert where
  L := [(43, []), (7, [])]
  env := [(43, [[0, 3, 7, 0], [1, 0, 0], [1, 3, 7, 0]],
    [([], [5, 7, 0], []), ([0], [5, 7, 0], []), ([0], [0, 0, 1], [1]), ([], [8, 1, 1, 0, 0, 1, 1, 2], [0, 1, 1, 2, 2])])]
  main := ([[0, 3, 7, 0], [1, 3, 7, 0], [0, 4, 7, 0, 0], [0, 4, 7, 0, 1, 2], [0, 2, 43], [0, 4, 7, 0, 1, 3]],
    [([], [5, 7, 0], []), ([0], [5, 7, 0], []), ([], [9, 1, 1, 0, 0, 1, 1], [0, 1, 1]), ([], [4, 43, 129], [2]), ([], [6, 7, 0, 0], [0]),
      ([], [6, 7, 0, 1, 2, 1], [0, 4, 0]), ([], [6, 7, 0, 1, 3, 1], [0, 5, 0]), ([], [7, 1, 1, 4, 4, 5, 5, 0, 1], [0, 1, 3, 6, 0])])
  tree _ := .app 7 0 3 6 (.const ``keep 3 2) (.ctor ``Nat.succ 1 ![5] ![.ctor ``Nat.succ 1 ![4] ![.ctor ``Nat.zero 0 ![] ![]]])
  S₀ := [(``keep, [])]
  kept := [(``keep, [], ([[0, 3, 7, 0], [1, 0, 0], [1, 3, 7, 0]],
    [([], [5, 7, 0], []), ([0], [5, 7, 0], []), ([0], [0, 0, 1], [1]), ([], [8, 1, 1, 0, 0, 1, 1, 2], [0, 1, 1, 2, 2]),
      ([], [9, 1, 1, 0, 0, 2, 2], [0, 1, 1])]), fun _ => .lam 3 4 2 1 .var)]

run_elab do
  let s := (← Hydropus.sourceOf {} (.app (.const ``keep .nil) (.lit (.natVal 2)))).toUserSource.src
  let v := classView (EnvView.ofEnvironment (← getEnv)) s
  let ns := classNames v s.cfg s.e
  let out := match kernelPure ({} : Hydropus.Config).route.box s with
    | .ok ds => (emit {} ds).toBool
    | .error _ => false
  let test := fun (m : ℕ) (c : RawCert) => derivedJB (fun E _ _ _ _ _ _ _ => .ok (c.toCert E)) m 300 (classP v ns) s
  let c := keepCert
  unless boxB s && inClass 300 ns v s && out && test 7 c do
    throwError "boxB {boxB s}, inClass {inClass 300 ns v s}, module {out}, derivedJB {test 7 c}"
  let changed : List (String × RawCert) := [("another numeral", { c with tree := fun _ => .app 7 0 3 5 (.const ``keep 3 2) (.ctor ``Nat.succ 1 ![4]
      ![.ctor ``Nat.zero 0 ![] ![]]) }),
    ("a proof", { c with tree := fun _ => .proof 7 0 }), ("not kept", { c with S₀ := [] }), ("no body", { c with kept := [] }),
    ("another body", { c with kept := c.kept.map fun k => (k.1, k.2.1, k.2.2.1, fun _ => .var) }),
    ("no environment", { c with env := [] }), ("no instance of keep", { c with L := c.L.drop 1 })]
  for (n, c) in changed do
    if test 7 c then throwError "accepted: {n}"

end Hydropus.Univ.TreeTest
