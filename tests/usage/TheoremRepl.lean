import Hydropus.Theorem
import Hydropus.Impl

/-!
# Test of `hydropus_theorem`: replaced functions, literals in proofs, and refusals

Run from `proof/Middle` after `lake build Hydropus.Theorem`: `lake env lean -M 12000 ../../tests/usage/TheoremRepl.lean`. `Theorem.lean` has the first examples.
-/

open Lean Elab Command

/-! ## A refusal is an error, and no constant is left

`addDecl` gives a refused declaration to the environment as an axiom. If Lean checks in another thread, the caller sees no error. So the steps of the command
go through `Steps.addChecked`. -/

/-- A step that is false. -/
def falseStep : CoreM Unit := do
  discard <| Hydropus.Steps.addTheorem `falseStep.thm (mkApp3 (mkConst ``Eq Hydropus.Steps.us1) (mkConst ``Bool) (mkConst ``Bool.false) (mkConst ``Bool.true))
    (Hydropus.Steps.evalTrue (mkConst ``Bool.false))

/--
error: Lean's kernel refuses the step `falseStep.thm`, so there is no theorem.
  (kernel) declaration type mismatch, 'falseStep.thm' has type
    false = false
  but it is expected to have type
    false = true
-/
#guard_msgs in run_cmd liftCoreM falseStep

-- the same with the options under which Lean does not say no at once, or never
set_option Elab.async true in
/--
error: Lean's kernel refuses the step `falseStep.thm`, so there is no theorem.
  (kernel) declaration type mismatch, 'falseStep.thm' has type
    false = false
  but it is expected to have type
    false = true
-/
#guard_msgs in run_cmd liftCoreM falseStep

set_option debug.skipKernelTC true in
/--
error: Lean's kernel refuses the step `falseStep.thm`, so there is no theorem.
  (kernel) declaration type mismatch, 'falseStep.thm' has type
    false = false
  but it is expected to have type
    false = true
-/
#guard_msgs in run_cmd liftCoreM falseStep

run_cmd if (← getEnv).contains `falseStep.thm then throwError "a refused step is in the environment"

/-! The command as a whole: the name of a step, the ninth one, is taken. Nothing of the theorem is left. -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

def taken.env.n1.decls : Nat := 0

/--
info: At the default options the conclusion is `Route.CorrectPart`: numbers of any size.
---
error: Lean's kernel refuses the step `taken.env.n1.decls`, so there is no theorem.
  (kernel) constant has already been declared 'taken.env.n1.decls'
-/
#guard_msgs in hydropus_theorem taken : double 5

run_cmd for n in [`taken, `taken.new, `taken.env.n1.sigs, `taken.env.n1.checked] do
  if (← getEnv).contains n then throwError "`{n}` is left"

/-! ## Two functions that are replaced: one by `@[csimp]`, and one by `@[implemented_by]` that calls the first, before and after -/

def fastDouble (n : Nat) : Nat := n + n

@[csimp] theorem double_eq : @double = @fastDouble := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show double n + 2 = (n + 1) + (n + 1); rw [ih, Nat.succ_add_eq_add_succ]; rfl

def fastQuad (n : Nat) : Nat := double (n + n)

@[implemented_by fastQuad] def quad : Nat → Nat
  | 0 => 0
  | n + 1 => quad n + double 2

@[hydropus_impl] theorem quad_eq : @quad = @fastQuad := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show quad n + 4 = double ((n + 1) + (n + 1)); rw [ih, Nat.succ_add]; rfl

hydropus_theorem quad_correct : quad 100000

example : Hydropus.CorrectReplAt quad_correct.source (Hydropus.newOf quad_correct.new) quad_correct.main quad_correct.userTerm := quad_correct

/-- info: 'quad_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quad_correct
