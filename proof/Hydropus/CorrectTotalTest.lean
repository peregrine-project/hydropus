import Hydropus.CorrectTotal
import NaturalModel.Er.Gen.MachAccTest

/-!
# The computed premises of `compile_correct_total` on three programs

`runTotal n` computes for the source of the command (`sourceOf`) the premises `hcfg`, `h` (`checksB`), `hcl` (`inClass`, with the
check `kernelOpsB`), `hp` (`kernelPure`) and `ho` (`emit`). The file fails to build if one of them does not hold. Not computed: the
tower of inaccessible cardinals. `pLen` and `pMap` use recursive functions of the library.
-/

set_option autoImplicit false

namespace Hydropus.TotalTest

open Lean Erasure EraseProof NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest

def runTotal (n : Name) : Elab.TermElabM Unit := do
  let e : Lean.Expr := .const n .nil
  -- the unfolding equations have to be in the environment before the view is taken
  let _ ← progM n cfgM
  let u := (← Hydropus.sourceOf {} e).toUserSource
  let s := u.src
  unless (u.user.cfg.nat matches .machine) && (u.user.cfg.structural matches .unsafeRec) do throwError "{n}: hcfg"
  unless Hydropus.checksB none u do throwError "{n}: checksB"
  let v := Hydropus.classView (EnvView.ofEnvironment (← getEnv)) s
  let ns := classNames v s.cfg s.e
  unless Hydropus.inClass 300 ns v s do throwError "{n}: inClass ({ns.length} declarations)"
  match Hydropus.kernelPure ({} : Hydropus.Config).route.box s with
  | .error r => throwError "{n}: kernelPure: {toString r}"
  | .ok ds => match Hydropus.emit {} ds with
    | .error r => throwError "{n}: emit: {toString r}"
    | .ok _ => logInfo s!"{n}: the computed premises hold ({ns.length} declarations)"

run_elab runTotal ``pHalf
run_elab runTotal ``pLen
run_elab runTotal ``pMap

end Hydropus.TotalTest
