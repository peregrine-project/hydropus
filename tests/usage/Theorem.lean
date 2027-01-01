import Hydropus.Theorem

/-!
# Test of `hydropus_theorem`

Run from `proof/Middle` after `lake build Hydropus.Theorem`: `lake env lean ../../tests/usage/Theorem.lean`. It takes two minutes (AArch64) and
4 GB of resident memory, of which 3 GB are the mapped files of the library. The test is run with the memory limit `-M 12000`.
-/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

hydropus_theorem double_correct : double 5

example : Hydropus.CorrectAt double_correct.source (Hydropus.newOf double_correct.new) double_correct.main := double_correct

/-- info: 'double_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms double_correct

/-! ## A function that is replaced by another one, at a large literal -/

def fastDouble (n : Nat) : Nat := n + n

@[csimp] theorem double_eq : @double = @fastDouble := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => show double n + 2 = (n + 1) + (n + 1); rw [ih, Nat.succ_add_eq_add_succ]; rfl

/--
info: In the program that is compiled functions are replaced: `double` by `fastDouble`. The theorem is `Hydropus.CorrectReplAt`. The proof of the equation uses these axioms of its program: [_hydropus_main._repl_eq].
---
info: At the default options the conclusion is `Route.CorrectPart`: numbers of any size.
-/
#guard_msgs in hydropus_theorem fast_correct : double 100000

example : Hydropus.CorrectReplAt fast_correct.source (Hydropus.newOf fast_correct.new) fast_correct.main fast_correct.userTerm := fast_correct

/-- info: 'fast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fast_correct
