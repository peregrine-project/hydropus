import Hydropus.FeaturesClass

/-!
# A user's constant with a name that the pass `natBody` gives

The pass renames `Nat.pred` to `Nat.pred.natBody_`. Without the check
`rnOkB`, `kernelPureR` returned a program with the value 2007 for `fresh`, whose value is 1006, and one with the value 5 for `fresh2`.
-/

set_option autoImplicit false

/-- A user's function with the name that the pass gives to `Nat.pred`. -/
def Nat.pred.natBody_ (n : Nat) : Nat := n + 1000

namespace Hydropus.FreshTest

open Lean NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest
open LcnfProof.PassB.N (decS)

def fresh : Nat := Nat.pred 6 + Nat.pred.natBody_ 1
def fresh2 : Nat := Nat.pred.natBody_ 1 + Nat.pred 6
/-- The pass renames here too, and no name is taken. -/
def noClash : Nat := Nat.pred 6 + 1001
/-- The user's name occurs, and no operation has a body. -/
def noPass : Nat := Nat.pred.natBody_ 1 + 5

example : fresh = 1006 ∧ fresh2 = 1006 ∧ noClash = 1006 ∧ noPass = 1006 := ⟨rfl, rfl, rfl, rfl⟩

/-- Does `kernelPureR` accept the program, and is the condition of the pass the reason for the refusal? -/
def verdict (n : Name) : Elab.TermElabM (Bool × Bool) := do
  let e : Lean.Expr := .const n .nil
  let _ ← progM n cfgM
  let s := (← sourceOf {} e).src
  match kernelPureR FeaturesClass.box s with
  | .ok _ => return (true, false)
  | .error r => return (false, r.step == (freshRefusal ([], .box)).step)

run_cmd Elab.Command.liftTermElabM do
  for n in ``fresh :: ``fresh2 :: .nil do
    unless (← verdict n) == (false, true) do throwError "{n}: not refused by the condition of the pass"
  for n in ``noClash :: ``noPass :: .nil do
    unless (← verdict n) == (true, false) do throwError "{n}: refused"

end Hydropus.FreshTest
