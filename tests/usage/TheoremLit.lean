import Hydropus.Theorem

/-!
# Test of `hydropus_theorem`: literals, without replacements

Run from `proof/Middle` after `lake build Hydropus.Theorem`: `lake env lean -M 12000 ../../tests/usage/TheoremLit.lean`. A literal above 16 is a variable while its
declaration is typed (`orForms`, `EraseProof/MachineEnv/EnvBuildD.lean`). Where the typing needs its value, the steps type the declaration with a unary
numeral, up to `Steps.litUnary`. Above that the driver's check has the value, but Lean's kernel needs more than 12 GB for it, and the command fails.
-/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

hydropus_theorem lit_correct : double 20

/-- info: 'lit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lit_correct

/-- The proof `rfl` computes with `40`, so `40` is no variable in its typing. -/
def forty : { n : Nat // Nat.beq n 40 = true } := ⟨40, rfl⟩

hydropus_theorem forty_correct : double forty.1

/-- info: 'forty_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forty_correct
