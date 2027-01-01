import Hydropus.Command

/-!
# Test of the option `guarantee`: the compiler refuses what it cannot guarantee

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/Guarantee.lean`. With `guarantee := true` a program is
compiled only if `Hydropus.class_correct` covers it, or for nested types `Hydropus.kernel_correct` with a computed value. Then no premise is
open: that the program has a value is proved too.
-/

namespace Guarantee

/-- Structural recursion over numbers. -/
def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + n

def useSum : Nat := sum 100

/-- `Hydropus.kernel_correct` does not apply: its check does not know the equations of quotients. -/
def quot : Nat := Quot.lift (r := fun (_ _ : Nat) => True) (fun _ => 5) (fun _ _ _ => rfl) (Quot.mk _ 3)

/-- A tree with a parameter. -/
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def Tree.size {α : Type} : Tree α → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

def tree : Nat := (Tree.node (.node .leaf 1 .leaf) 2 .leaf).size

/-- A nested type. -/
inductive Rose where
  | node : Nat → List Rose → Rose

def rose : Nat := match Rose.node 7 [.node 8 []] with
  | .node n _ => n

/-- Well-founded recursion. The theorem reads `Acc` as a definition, and `validate` says so. -/
def gc (m n : Nat) : Nat := if h : m = 0 then n else gc (n % m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

def useGc : Nat := gc 12 18

/-- Well-founded recursion with a proof by `omega`, which brings more than a thousand declarations: the check that the program has a value takes many minutes. -/
def log2 (n : Nat) : Nat := if h : n < 2 then 0 else log2 (n / 2) + 1
termination_by n

def useLog : Nat := log2 1000

partial def loop (n : Nat) : Nat := if n = 0 then 3 else loop (n - 1)

def useLoop : Nat := loop 2

end Guarantee

open Guarantee

/-! ## Accepted -/

/-- info: 4950 -/
#guard_msgs (info, drop warning) in #hydropus run useSum with { guarantee := true }
/-- info: 5 -/
#guard_msgs (info, drop warning) in #hydropus run quot with { guarantee := true }
/-- info: 2 -/
#guard_msgs (info, drop warning) in #hydropus run tree with { guarantee := true }
/-- info: 7 -/
#guard_msgs (info, drop warning) in #hydropus run rose with { guarantee := true }

/-- info: 6 -/
#guard_msgs (info, drop warning) in #hydropus run useGc with { guarantee := true }
/-- have the definitions of `Hydropus/AccModel.lean` -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useGc with { guarantee := true }

/-- info: The correctness theorem applies (Hydropus.class_correct: a number). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useSum with { guarantee := true }
/-- No premise is left open: the program has a value, and the module returns it. -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useSum with { guarantee := true }

-- without the option `validate` names the theorem too, where `kernel_correct` does not apply
/-- info: The correctness theorem applies (Hydropus.class_correct: a number). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate quot

/-! ## Refused, with the reason -/

-- whether the time limit or the check of the recursive call gives the reason depends on the speed of the machine
/-- no theorem without an open premise covers the program (option `guarantee`) -/
#guard_msgs (error, drop warning, substring := true) in #hydropus run useLog with { guarantee := true, timeLimit := 5 }
/-- error: Hydropus refuses the program. no theorem without an open premise covers the program (option `guarantee`) -/
#guard_msgs (error, drop warning, substring := true) in #hydropus validate useLog with { guarantee := true, timeLimit := 5 }
/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate useLog
/-- `Guarantee.loop` is an opaque constant -/
#guard_msgs (error, drop warning, substring := true) in #hydropus run useLoop with { guarantee := true }
/-- it needs `front := .kernel` -/
#guard_msgs (error, drop warning, substring := true) in #hydropus run useSum with { guarantee := true, front := .compiler }
