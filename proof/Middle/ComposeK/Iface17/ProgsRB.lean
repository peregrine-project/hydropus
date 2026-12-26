import Batteries.Tactic.OpenPrivate
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The balancing of a red-black tree with `Nat` keys

`node color left key right`, with Okasaki's balancing (C. Okasaki, "Red-black trees in a functional
setting", JFP 1999). The four patterns of the balancing are written as one-level matches: Lean's
compilation of the overlapping nested patterns adds about 350 auxiliary declarations to the closure. The
comparisons are `Nat.ble` and `cond`.

The file defines the tree type `RB`, the balancing functions, `RB.blacken` and the sum of the keys
`RB.sum`.

Counterpart: none (a test program).
-/

open Lean

namespace Middle.ComposeK.Iface17

/-- The colour of a node. -/
inductive Color : Type where
  | red : Color
  | black : Color

/-- A red-black tree with `Nat` keys. -/
inductive RB : Type where
  | leaf : RB
  | node : Color → RB → Nat → RB → RB

/-- `node black (node red a y r) z d` when `a` is not red: rotate when `r` is red. -/
def RB.balLR (a : RB) (y : Nat) (r : RB) (z : Nat) (d : RB) : RB :=
  match r with
  | .leaf => .node .black (.node .red a y .leaf) z d
  | .node cr b x c =>
    match cr with
    | .red => .node .red (.node .black a y b) x (.node .black c z d)
    | .black => .node .black (.node .red a y (.node .black b x c)) z d

/-- `node black (node red a y r) z d`: rotate when `a` or `r` is red. -/
def RB.balLL (a : RB) (y : Nat) (r : RB) (z : Nat) (d : RB) : RB :=
  match a with
  | .leaf => RB.balLR .leaf y r z d
  | .node ca a1 x b =>
    match ca with
    | .red => .node .red (.node .black a1 x b) y (.node .black r z d)
    | .black => RB.balLR (.node .black a1 x b) y r z d

/-- A black node whose left child may be red with a red child. -/
def RB.balL (l : RB) (z : Nat) (d : RB) : RB :=
  match l with
  | .leaf => .node .black .leaf z d
  | .node cl a y r =>
    match cl with
    | .red => RB.balLL a y r z d
    | .black => .node .black (.node .black a y r) z d

/-- `node black a x (node red l y d)` when `l` is not red: rotate when `d` is red. -/
def RB.balRR (a : RB) (x : Nat) (l : RB) (y : Nat) (d : RB) : RB :=
  match d with
  | .leaf => .node .black a x (.node .red l y .leaf)
  | .node cd c z e =>
    match cd with
    | .red => .node .red (.node .black a x l) y (.node .black c z e)
    | .black => .node .black a x (.node .red l y (.node .black c z e))

/-- `node black a x (node red l y d)`: rotate when `l` or `d` is red. -/
def RB.balRL (a : RB) (x : Nat) (l : RB) (y : Nat) (d : RB) : RB :=
  match l with
  | .leaf => RB.balRR a x .leaf y d
  | .node cl b z c =>
    match cl with
    | .red => .node .red (.node .black a x b) z (.node .black c y d)
    | .black => RB.balRR a x (.node .black b z c) y d

/-- A black node whose right child may be red with a red child. -/
def RB.balR (a : RB) (x : Nat) (r : RB) : RB :=
  match r with
  | .leaf => .node .black a x .leaf
  | .node cr l y d =>
    match cr with
    | .red => RB.balRL a x l y d
    | .black => .node .black a x (.node .black l y d)

/-- The root becomes black. -/
def RB.blacken : RB → RB
  | .leaf => .leaf
  | .node _ l x r => .node .black l x r

/-- The sum of the keys. -/
def RB.sum : RB → Nat
  | .leaf => 0
  | .node _ l x r => l.sum + x + r.sum

end Middle.ComposeK.Iface17
