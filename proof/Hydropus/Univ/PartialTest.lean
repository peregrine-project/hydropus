import Hydropus.Univ.PartialEnd
import NaturalModel.Er.Gen.MachAccTest

/-! All premises of `idApp_correct` on `(fun x => x) 2`, evaluated by compiled code, not by the kernel. The test refuses the number 1. It does
not refuse the levels `≤ 0`: these are excluded by the premise `1 ≤ m` of `derivedJ_of_idAppB`. -/

open Lean Erasure EraseProof NaturalModel.E4.Gen.Mach GenMachTest Hydropus Hydropus.Univ

run_elab do
  let s := (← Hydropus.sourceOf {} (.app (.lam `x (.const ``Nat .nil) (.bvar 0) .default) (.lit (.natVal 2)))).toUserSource.src
  let v := classView (EnvView.ofEnvironment (← getEnv)) s
  let ns := classNames v s.cfg s.e
  let out := match kernelPure ({} : Hydropus.Config).route.box s with
    | .ok ds => (emit {} ds).toBool
    | .error _ => false
  let test := fun m i => idAppB m 300 i (classP v ns) s
  unless boxB s && inClass 300 ns v s && out && test 7 2 && test 1 2 && !test 7 1 do
    throwError "boxB {boxB s}, inClass {inClass 300 ns v s}, module {out}, idAppB {test 7 2} {test 1 2} {test 7 1}"
