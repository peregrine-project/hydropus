import Hydropus.Entry.TotalOneTest

/-! A program with input and output (`tree_correct_env_checked`): at the responses 5 and 0 it asks for a number, writes 6 and ends with 7. -/

open Lean Hydropus.IO Hydropus.Entry.TotalOneTest

def rs50 : List Nat := .cons 5 (.cons 0 .nil)
def ops6 : List (Nat × Nat) := .cons (opGet, 0) (.cons (opPut, 6) .nil)
def ops5 : List (Nat × Nat) := .cons (opGet, 0) (.cons (opPut, 5) .nil)

example : next.trace rs50 = (ops6, some 7) := rfl

/-! The proposition of the check is the one of `run_kit`. -/

run_elab do
  let p := (runProp rs50 ops6 (some 7)).instantiate1 (.app (.const ``kit .nil) (.const ``next .nil))
  let q ← Elab.Term.elabTerm (← `(Hydropus.IO.run (kit next) (kit next 0) rs50 = outOf ops6 (some 7))) none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  Meta.check p
  unless ← Meta.isDefEq p q do throwError "another proposition"

run_elab withoutModifyingEnv do
  let D ← dataOfKit (.app (.const ``kit .nil) (.const ``next .nil))
  checkProgram D false
  checkRun D rs50 rs50 (ops6, some 7) (ops5, some 7)
