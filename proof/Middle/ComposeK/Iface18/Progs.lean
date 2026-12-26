import Middle.ComposeK.Iface16.Progs
import Middle.ComposeK.Iface16.Progs2
import Middle.ComposeK.Iface17.ProgsRB

/-!
# Programs that compare, in recursive functions

* `constFoldMain`: the benchmark `const_fold` (`benchmarks/FromLeanCommon/const_fold.lean`) with its nested
  patterns written as one-level matches. The benchmark itself has branches `| e => …`, which Lean compiles
  with `Nat.land`; the proofs behind `Nat.land` use `Acc`, for which no environment exists
  (`Iface19/AccBlock.lean`). The benchmark compiled without them is in `Iface19/EndCF.lean`.
  It tests `v = 0` at every leaf of the expression that it builds.
* `rbLtMain`: insertion into the red-black tree of `Iface17/ProgsRB.lean`, with `if` on `<` as in the
  benchmark `rbmap_beans`, at every node of the search path.
* `sortMain`: insertion sort with `if` on `≤`.

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Machine.NV

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

/-! ## Constant folding -/

/-- Arithmetic expressions. -/
inductive CExpr : Type where
  | var : Nat → CExpr
  | val : Nat → CExpr
  | add : CExpr → CExpr → CExpr
  | mul : CExpr → CExpr → CExpr

namespace CExpr

/-- A full tree of additions; the test `v = 0` is at each leaf. -/
def mk : Nat → Nat → CExpr
  | 0, v => if v = 0 then var 1 else val v
  | n + 1, v => add (mk n (v + 1)) (mk n (v - 1))

/-- `e₁ + e₂`, reassociated to the right. -/
def appendAdd : CExpr → CExpr → CExpr
  | var x, e => add (var x) e
  | val a, e => add (val a) e
  | add l r, e => add l (appendAdd r e)
  | mul l r, e => add (mul l r) e

/-- `e₁ * e₂`, reassociated to the right. -/
def appendMul : CExpr → CExpr → CExpr
  | var x, e => mul (var x) e
  | val a, e => mul (val a) e
  | add l r, e => mul (add l r) e
  | mul l r, e => mul l (appendMul r e)

/-- Reassociation to the right. -/
def reassoc : CExpr → CExpr
  | var x => var x
  | val a => val a
  | add l r => appendAdd (reassoc l) (reassoc r)
  | mul l r => appendMul (reassoc l) (reassoc r)

/-- `a + (l + r)` when `r` is no value. -/
def addL (a : Nat) (l r : CExpr) : CExpr :=
  match l with
  | var x => add (val a) (add (var x) r)
  | val b => add (val (a + b)) r
  | add l1 l2 => add (val a) (add (add l1 l2) r)
  | mul l1 l2 => add (val a) (add (mul l1 l2) r)

/-- `a + (l + r)`. -/
def addR (a : Nat) (l r : CExpr) : CExpr :=
  match r with
  | var x => addL a l (var x)
  | val b => add (val (a + b)) l
  | add r1 r2 => addL a l (add r1 r2)
  | mul r1 r2 => addL a l (mul r1 r2)

/-- `a + e`. -/
def addV (a : Nat) (e : CExpr) : CExpr :=
  match e with
  | var x => add (val a) (var x)
  | val b => val (a + b)
  | add l r => addR a l r
  | mul l r => add (val a) (mul l r)

/-- The sum of two folded expressions. -/
def foldAdd (e₁ e₂ : CExpr) : CExpr :=
  match e₁ with
  | var x => add (var x) e₂
  | val a => addV a e₂
  | add l r => add (add l r) e₂
  | mul l r => add (mul l r) e₂

/-- `a * (l * r)` when `r` is no value. -/
def mulL (a : Nat) (l r : CExpr) : CExpr :=
  match l with
  | var x => mul (val a) (mul (var x) r)
  | val b => mul (val (a * b)) r
  | add l1 l2 => mul (val a) (mul (add l1 l2) r)
  | mul l1 l2 => mul (val a) (mul (mul l1 l2) r)

/-- `a * (l * r)`. -/
def mulR (a : Nat) (l r : CExpr) : CExpr :=
  match r with
  | var x => mulL a l (var x)
  | val b => mul (val (a * b)) l
  | add r1 r2 => mulL a l (add r1 r2)
  | mul r1 r2 => mulL a l (mul r1 r2)

/-- `a * e`. -/
def mulV (a : Nat) (e : CExpr) : CExpr :=
  match e with
  | var x => mul (val a) (var x)
  | val b => val (a * b)
  | add l r => mul (val a) (add l r)
  | mul l r => mulR a l r

/-- The product of two folded expressions. -/
def foldMul (e₁ e₂ : CExpr) : CExpr :=
  match e₁ with
  | var x => mul (var x) e₂
  | val a => mulV a e₂
  | add l r => mul (add l r) e₂
  | mul l r => mul (mul l r) e₂

/-- Constant folding. -/
def constFolding : CExpr → CExpr
  | var x => var x
  | val a => val a
  | add l r => foldAdd (constFolding l) (constFolding r)
  | mul l r => foldMul (constFolding l) (constFolding r)

/-- The value, with every variable `0`. -/
def eval : CExpr → Nat
  | var _ => 0
  | val v => v
  | add l r => eval l + eval r
  | mul l r => eval l * eval r

end CExpr

/-- The value of the expression plus that of the folded one. -/
def constFoldMain (n : Nat) : Nat :=
  let e := CExpr.mk n 1
  let v₁ := e.eval
  let v₂ := e.reassoc.constFolding.eval
  v₁ + v₂

/-! ## A red-black tree with `<` -/

/-- Insertion below the root, with `<` and `if`. -/
def insLt : RB → Nat → RB
  | .leaf, k => .node .red .leaf k .leaf
  | .node c l x r, k =>
    if k < x then
      match c with
      | .red => .node .red (insLt l k) x r
      | .black => RB.balL (insLt l k) x r
    else if x < k then
      match c with
      | .red => .node .red l x (insLt r k)
      | .black => RB.balR l x (insLt r k)
    else .node c l x r

/-- `n` insertions of the keys `n, …, 1`. -/
def fill : Nat → RB
  | 0 => .leaf
  | n + 1 => (insLt (fill n) (n + 1)).blacken

/-- The sum of the keys of the tree with the keys `1, …, n`. -/
def rbLtMain (n : Nat) : Nat := (fill n).sum

/-! ## Insertion sort -/

/-- Insertion in a sorted list. -/
def insertLe (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs => if k ≤ x then k :: x :: xs else x :: insertLe k xs

/-- Insertion sort. -/
def sortLe : List Nat → List Nat
  | [] => []
  | x :: xs => insertLe x (sortLe xs)

/-- The first element, `0` if there is none. -/
def first : List Nat → Nat
  | [] => 0
  | x :: _ => x

/-- The least element of `n, …, 1`, by sorting. -/
def sortMain (n : Nat) : Nat := first (sortLe (down n))

/-! ## The programs

The generated environment depends on the declarations and not on the main term, so the small tests share
one program. The two larger ones have their own: a run of the generator in the kernel has a cost that grows
with the square of the number of declarations. -/

/-- The functions of the small tests, called in one term. -/
def cmpAll (n : Nat) : Nat := ltIf n + (beqIf n + (leIf n + (litMatch n + sortMain n)))

set_option maxRecDepth 20000 in
#k16 cmpAll 2

set_option maxRecDepth 20000 in
#k16 constFoldMain 1

set_option maxRecDepth 20000 in
#k16 rbLtMain 2

end Middle.ComposeK.Iface18
