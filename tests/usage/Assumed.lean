import Hydropus.Command

/-!
# Test of programs with declarations that the typed environment refuses, and of recursion without a value

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Assumed.lean`. A theorem that the typed environment does
not accept is an axiom of the program of the theorem, and `validate` names it. A function by well-founded recursion that Lean's kernel does not
reduce computes in the program of the theorem by 1000 unfoldings of its equation (option `unfold`); with `unfold := 0` it has no value there, and
`validate` says that the theorem does not apply.
-/

namespace Assumed

/-- Its proofs use `Nat.mod_lt`, which the typed environment accepts: nothing is assumed. -/
def gcds : Nat := Nat.gcd 1071 462

/-- Recursion on a measure. The typed environment does not accept the block `Acc`, and of the proofs that remain without it, some use quotients. -/
def halves (n : Nat) : Nat := if h : n = 0 then 0 else halves (n / 2) + 1
termination_by n
decreasing_by omega

def useHalves : Nat := halves 100

/-- Recursion on a lexicographic order: no measure in `Nat`. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

def useAck : Nat := ack 2 3

/-- Structural recursion: nothing is assumed. -/
def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + n

def useSum : Nat := sum 100

end Assumed

open Assumed

-- the values
/-- info: 21 -/
#guard_msgs (info, drop warning) in #hydropus run gcds
/-- info: 9 -/
#guard_msgs (info, drop warning) in #hydropus run useAck

/-- info: 7 -/
#guard_msgs (info, drop warning) in #hydropus run useHalves

/--
info: The correctness theorem applies (Hydropus.kernel_correct: value).
holds  prepCheckD
holds  frontEndB
holds  frontChecksCB
holds  compileK4E 3 gives a program
holds  textT gives a text: the part of the module that a run can reach
holds  LeanMN.Eval: the program has the value 21
The theorems of the program: Lean's kernel accepts their proofs, the definitions, the inductive types and the main term.
-/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate gcds

/-- info: The correctness theorem applies -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useHalves
/-- In the program of the theorem these are assumed by their statement, since the typed environment has no proof of them -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useHalves

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useAck
/-- error: The correctness theorem does not apply -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useAck with { unfold := 0 }
/-- the program has no value in the semantics of the theorem: a call of `Assumed.ack` -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useAck with { unfold := 0 }

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useSum
