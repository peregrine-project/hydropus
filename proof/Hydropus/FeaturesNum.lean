import Hydropus.FeaturesClass
import Hydropus.CorrectTotalNum

/-!
# The number of the source term on the programs of `tests/usage/Features.lean`

`expectNum`: the premise `numB` of `compile_correct_num` holds, and the number that it computes is the one of the `#guard` in the file.
-/

set_option autoImplicit false

namespace Hydropus.FeaturesClass

open Lean Erasure NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest

/-- The depth of the evaluation in the tests. The theorem holds for every depth. -/
def numDepth : Nat := 100000

/-- The value that the file states for the program. -/
def guardOf (n : Name) : Option Nat := (text.splitOn "\n").findSome? fun l => match l.splitOn " " with
  | ["#guard", m, "==", v] => if `Features ++ m.toName == n then v.toNat? else none
  | _ => none

/-- The number of the program `n` at the first fuel at which there is one, and the time in ms. -/
def numberOf (n : Name) : Elab.TermElabM (Option Nat × Nat) := do
  let (u, v, _) ← classData (.const n .nil)
  let s := u.src
  let ns := classNames v s.cfg s.e
  let t ← IO.monoMsNow
  let r := classFuels.findSome? fun k => numSrc? k numDepth ns v s
  if r.isNone then return (none, (← IO.monoMsNow) - t)
  return (r, (← IO.monoMsNow) - t)

/-- The programs `ns` (names with spaces between them) of `Features.lean` have the number that the file states. -/
def expectNum (ns : String) : Elab.Command.CommandElabM Unit := do
  let env ← featuresEnv
  for n in ns.splitOn " " do
    let p := `Features ++ n.toName
    unless programs.contains p do throwError "{p}: not in Features.lean"
    let (r, t) ← Elab.Command.liftTermElabM <| withoutModifyingEnv do
      setEnv env
      numberOf p
    IO.eprintln s!"{p}: {r} ({t} ms)"
    unless r.isSome && r == guardOf p do throwError "{p}: the number is {r}, the file has {guardOf p}"

end Hydropus.FeaturesClass
