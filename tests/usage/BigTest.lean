import Hydropus.Command

/-!
# Test: the options for numbers of any size, and what happens at the limits

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/BigTest.lean`. The values of programs with large numbers are in `Big.lean`.
-/

def two : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * two n

/-! The two modules give the same number. -/

/-- info: 1267650600228229401496703205376 -/
#guard_msgs (info, drop warning) in #hydropus run (two 100)

/-- info: 1267650600228229401496703205376 -/
#guard_msgs (info, drop warning) in #hydropus run (two 100) with { numbers := .small }

/-- info: 1267650600228229401496703205376 -/
#guard_msgs (info, drop warning) in #hydropus run (two 100) with { optimize := false }

/-! `validate` names the conclusion. -/

/-- Conclusion (Route.CorrectPart): the program returns its number, of any size, or an operation of the model fails. -/
#guard_msgs (substring := true) in #hydropus validate (two 100)

/-- Conclusion (Route.Correct): for numbers below 2^63 (option `numbers`). The theorem says nothing about a run that makes a larger number. -/
#guard_msgs (substring := true) in #hydropus validate (two 100) with { numbers := .small }

/-! An exponent of `2^64` or more: the module asks for `2^64 - 1` bytes, and the run stops. No number is printed. The function `lean_nat_big_mod` makes the same request
for the `2^32`-th reference to a number, so the message names both. -/

/-- a number is too large for the memory, or an object got its 2^32-th reference -/
#guard_msgs (substring := true, error, drop warning) in #hydropus run (2 ^ (2 ^ 64))

/-! Another object file with the kernels is only for the module for numbers of any size. -/

/-- option `kernels`: the module of this program has no functions for large numbers of its own -/
#guard_msgs (substring := true, error, drop warning) in #hydropus run (two 100) with { numbers := .small, kernels := some "none.o" }
