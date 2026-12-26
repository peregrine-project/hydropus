import Hydropus.Theorem

/-!
# Test of `hydropus_theorem`

Run from `proof/Middle` after `lake build Hydropus.Theorem`: `lake env lean ../../tests/usage/Theorem.lean`. It takes a minute
(AArch64) and much memory.
-/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

hydropus_theorem double_correct : double 5

example : Hydropus.CorrectAt double_correct.source (Hydropus.newOf double_correct.new) double_correct.main := double_correct

/-- info: 'double_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms double_correct
