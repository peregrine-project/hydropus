import Hydropus.IO.CodeWord
import NaturalModel.Er.Gen.MachAccTest

/-! # Tests: the computed premises of `code_of_runs_word`, in compiled code -/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Hydropus.IO.Test.WordClass

def add2 (x : Nat) : Nat := x + 2
def dbl (x : Nat) : Nat := x + x
/-- Doubling by recursion. -/
def dblS : Nat → Nat
  | 0 => 0
  | n + 1 => dblS n + 2

/-- The number of a numeral. -/
def numOf : Lean.Expr → Option Nat
  | .lit (.natVal j) => some j
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) a => (numOf a).map (· + 1)
  | _ => none

open NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest in
/-- All premises of `code_of_runs_word` but the tower for the program `n`; the runs of `RunsAt` only at a few numbers. -/
def premisesHold (n : Name) (g : Nat → Nat) : Elab.TermElabM Unit := do
  let e : Lean.Expr := mkConst n
  discard <| progM n cfgM
  let u := (← sourceOf {} e).toUserSource
  let s := u.src
  unless (u.user.cfg.nat matches .machine) && (u.user.cfg.structural matches .unsafeRec) do throwError "{n}: hcfg"
  unless checksB none u do throwError "{n}: checksB"
  let v := classView (EnvView.ofEnvironment (← getEnv)) s
  let ns := classNames v s.cfg s.e
  unless inClassFun 300 ns v s do throwError "{n}: inClassFun"
  let P := classP v ns
  unless KleeneReal.natCtorB P ``Nat.zero 0 && KleeneReal.natCtorB P ``Nat.succ 1 && headB P s.e do throwError "{n}: the check of RunsAt at {s.e}"
  for x in #[0, 1, 7] do
    let r := EraseProof.ProgModel.Gen.evalRC (KleeneReal.srcEnv P) (fun _ _ _ => false) 3000 (.app s.e (.lit (.natVal x)))
    unless r.bind numOf = some (g x) do throwError "{n}: the run of the source at {x}: {r}"
  let .ok ds := kernelPure ({} : Config).route.box s | throwError "{n}: kernelPure"
  let .ok o := emit { io := .function } ds | throwError "{n}: emit"
  unless o.whole do throwError "{n}: whole"

run_elab premisesHold ``add2 (· + 2)
run_elab premisesHold ``dbl (2 * ·)
run_elab premisesHold ``dblS (2 * ·)

end Hydropus.IO.Test.WordClass
