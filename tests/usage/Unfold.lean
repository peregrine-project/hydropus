import Hydropus.Command

/-!
# Test of the option `unfold`: functions that Lean's kernel does not compute

Run from `proof/Middle` after `lake build HydropusCommand Hydropus.Backend`: `lake env lean ../../tests/usage/Unfold.lean`. The expected messages
are written before each command; most are a part of the message, since the rest is a long list of axioms.

The function of `N` unfoldings is a replacement with a proof, as one by `@[csimp]` (`tests/usage/Replace.lean`), so the message says
`Hydropus.kernel_correct: value, replaced`.
-/

/-- The measure is a pair. -/
def ack (m n : Nat) : Nat :=
  if _ : m = 0 then n + 1 else if _ : n = 0 then ack (m - 1) 1 else ack (m - 1) (ack m (n - 1))
termination_by (m, n)

def small : Nat := ack 1 1

/-- info: 3 -/
#guard_msgs (info, drop warning) in #hydropus run small with { translator := .builtin, checked := true }

/--
info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced).
holds  replCheckD
holds  frontEndB
holds  frontChecksCB
holds  compileK4E 3 gives a program
holds  textT gives a text: the part of the module that a run can reach
holds  LeanMN.Eval: the program has the value 3
-/
#guard_msgs (substring := true) in #hydropus validate small

/--
Lean's kernel does not compute `ack` (the recursion is not on a measure in Nat, or it is a partial_fixpoint). In the program of the theorem such a function computes by 1000 unfoldings of its equation (option `unfold`), and `replCheckD` checks the proof that the number of the program is that of your own term. If the program calls it with a deeper recursion, the program has no value in the semantics of the theorem, and the theorem says nothing about it.
-/
#guard_msgs (substring := true) in #hydropus validate small

/-! Without unfoldings: the program calls a function that has no value. The command leaves no declarations behind, so it can be asked again. -/

/--
FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a call of `ack`
-/
#guard_msgs (substring := true) in #hydropus validate small with { unfold := 0 }

/-! ## The same function by patterns -/

/-- Its uses in the pairs have no arguments; the comparison of the pairs must not go through all unfoldings. -/
def ackP : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackP m 1
  | m + 1, n + 1 => ackP m (ackP (m + 1) n)
termination_by m n => (m, n)

def patterns : Nat := ackP 2 3

/-- info: 9 -/
#guard_msgs (info, drop warning) in #hydropus run patterns

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value, replaced). -/
#guard_msgs (substring := true) in #hydropus validate patterns

/-! ## The function returns a function -/

def wait (a b : Nat) : Nat → Nat := if _h : a = 0 then fun _ => b else fun x => wait (a - x - 1) (b + 1) x
termination_by (a, b)

def closure : Nat := wait 3 0 1

/--
`wait` returns a function. If the recursion goes on inside the function that it returns, the call has no value in the theorem, for any number of unfoldings, and the theorem says nothing about the program.
-/
#guard_msgs (substring := true) in #hydropus validate closure

/-! ## The type of a definition mentions the function: the function stays, and the theorem says nothing about its calls -/

theorem bound_pos : 0 < ack 0 2 := by rw [ack]; decide
def inType : Fin (ack 0 2) := ⟨0, bound_pos⟩
def dependent : Nat := inType.val + 1

/--
The option `unfold` does not apply: `inType`: a type or a proof depends on the use of `ack`
-/
#guard_msgs (substring := true) in #hydropus validate dependent

/-! ## A name of the source is taken: the function stays -/

def tri (m n : Nat) : Nat := if _ : m = 0 then n else if _ : n = 0 then tri (m - 1) m else tri m (n - 1)
termination_by (m, n)
def tri._hydropus_new : Nat := 7
def small2 : Nat := tri 1 1

/--
The option `unfold` does not apply: `tri`: it is not unfolded: the name tri._hydropus_new is taken
-/
#guard_msgs (substring := true) in #hydropus validate small2
