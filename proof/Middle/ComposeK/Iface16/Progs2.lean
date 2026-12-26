import Batteries.Tactic.OpenPrivate
import Mathlib.SetTheory.Cardinal.Regular

/-!
# A second batch of small programs

Written after the first batch (`Progs.lean`) was evaluated and before any of these was: the first batch
has few failures, so these leave its class on purpose, with programs that are still ordinary: recursion
that is not structural, `≤`, `%`, `/`, `^`, pairs, `Option`, lists, mutual recursion.

Counterpart: none (test programs).
-/

open Lean

namespace Middle.ComposeK.Iface16

/-- 26. `if` on `≤` (`Nat.decLe`). -/
def leIf (n : Nat) : Nat := if n ≤ 3 then n else 3

/-- Fibonacci numbers in pairs. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

/-- The list `n, …, 1`. -/
def down : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: down n

/-- 32. A `match` on several literals. -/
def litMatch (n : Nat) : Nat :=
  match n with
  | 0 => 5
  | 2 => 7
  | 5 => 1
  | _ => 0

end Middle.ComposeK.Iface16
