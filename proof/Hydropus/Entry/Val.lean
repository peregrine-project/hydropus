import Hydropus.IO.RunEq

/-!
# Values of first-order types as trees and as words

A program with arguments and results of first-order types exchanges them with its driver as **words**, numbers below `2^63`, through the operations of
`Tree` (`Hydropus/IO/Prog.lean`). The driver reads no layout of an object.

* `Val`: the tree of constructors of a value. The numbers of the constructors are those of the declaration; proofs and types are left out.
* `words`, `parse`: a tree as a list of words, and back. **`parse_words`**: the words of a list of trees give the trees.
* `Step`: the machine that reads words: each word changes a stack of trees. The driver in C has the same machine.
* `entry g`: the program that reads the words of its arguments, and writes those of the result of `g`. **`entry_trace`**: what it does.

This file imports nothing but `Tree`, so a program that uses it can be compiled.
-/

namespace Hydropus.Entry

open Hydropus.IO (Tree)

/-- **The tree of a value of a first-order type.** `nil` and `cons` are the list of the fields of a constructor. -/
inductive Val where
  /-- A natural number. -/
  | num (n : Nat)
  /-- The constructor with the number `c` in the declaration, at its fields. -/
  | con (c : Nat) (fs : Val)
  /-- No more fields. -/
  | nil
  /-- A field, and the ones after it. -/
  | cons (v vs : Val)
  deriving Repr, DecidableEq, Inhabited

/-- A list of trees as one tree. -/
def Val.list : List Val → Val
  | [] => .nil
  | v :: vs => .cons v (Val.list vs)

/-- The number of nodes of a tree: a bound for the recursion of the functions that read a value from it (`Hydropus/Entry/Codec.lean`). -/
def Val.size : Val → Nat
  | .num _ => 1
  | .con _ fs => fs.size + 1
  | .nil => 1
  | .cons v vs => v.size + vs.size

/-! For the proofs of `Law.lean`, which are made in the environment of the user. -/

theorem Val.size_pos : ∀ v : Val, 0 < v.size
  | .num _ => Nat.one_pos
  | .con _ _ => Nat.succ_pos _
  | .nil => Nat.one_pos
  | .cons v _ => Nat.lt_of_lt_of_le v.size_pos (Nat.le_add_right _ _)

theorem size_field {c : Nat} {fs : Val} {k : Nat} (h : (Val.con c fs).size ≤ k + 1) : fs.size ≤ k := Nat.le_of_succ_le_succ h
theorem size_head {v vs : Val} {k : Nat} (h : (Val.cons v vs).size ≤ k) : v.size ≤ k := Nat.le_trans (Nat.le_add_right _ _) h
theorem size_tail {v vs : Val} {k : Nat} (h : (Val.cons v vs).size ≤ k) : vs.size ≤ k := Nat.le_trans (Nat.le_add_left _ _) h

/-! ## Words -/

/-- The base `2 ^ 60` of the digits of a number. A word is a digit or a number of a constructor, and two bits for its kind.
A product of small literals, from the time when the class of the correctness theorem had no literals above 4096; now it reads literals up to
`2 ^ 62 - 1` as machine numbers. Not a power: its environment has other axioms, and the compiled programs with it have undefined behaviour in the
model. -/
abbrev base : Nat := 64 * 64 * 64 * 64 * 64 * 64 * 64 * 64 * 64 * 64

/-- The words of a number to the base `b`, before the words `ws`: the first one is the digit of the highest place. The fuel is a bound on the number of
digits. The base is an argument: with `base` in the body, the check of the unfolding equation in the class computes `2 ^ 60` in unary, and does not end. -/
def digits (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, n, ws => (4 * n) :: ws
  | k + 1, n, ws => if n < b then (4 * n) :: ws else digits b k (n / b) ((4 * (n % b) + 1) :: ws)

/-- **The words of a tree, before the words `ws`.** The fields come before their constructor. -/
def Val.onto : Val → List Nat → List Nat
  | .num n, ws => digits base n n ws
  | .con c fs, ws => fs.onto ((4 * c + 2) :: ws)
  | .nil, ws => 3 :: ws
  | .cons v vs, ws => vs.onto (v.onto (7 :: ws))

/-- The words of a tree. -/
def Val.words (v : Val) : List Nat := v.onto []

/-- One more digit of the number on the stack. -/
def pushDigit (d : Nat) : List Val → List Val
  | [] => []
  | .num n :: st => .num (n * base + d) :: st
  | .con _ _ :: _ => []
  | .nil :: _ => []
  | .cons _ _ :: _ => []

/-- The constructor `c` at the fields on the stack. -/
def pushCon (c : Nat) : List Val → List Val
  | [] => []
  | fs :: st => .con c fs :: st

/-- The field on the stack before those that are under it. -/
def pushCons : List Val → List Val
  | [] => []
  | [_] => []
  | v :: vs :: st => .cons v vs :: st

/-- **What a word does to a stack of trees.** A word that does not fit leaves the empty stack. A `match` without `_`: this one is compiled with a proof
by recursion on `Acc`, which the typed environment of the correctness theorem does not have. -/
def step (st : List Val) (w : Nat) : List Val :=
  match w % 4 with
  | 0 => .num (w / 4) :: st
  | 1 => pushDigit (w / 4) st
  | 2 => pushCon (w / 4) st
  | _ + 3 => match w / 4 with
    | 0 => .nil :: st
    | _ + 1 => pushCons st

/-- The stack after some words. -/
def run (st : List Val) (ws : List Nat) : List Val := ws.foldl step st

/-- The trees of a list of words: the first one was read first. -/
def parse (ws : List Nat) : List Val := (run [] ws).reverse

theorem lt_pow_digits {n : Nat} : n < base ^ (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

/-- Digits after a number `m` that is on the stack: none, or all but the highest one. -/
theorem run_digits : ∀ (k n : Nat) (ws : List Nat) (st : List Val), n < base ^ (k + 1) → run st (digits base k n ws) = run (.num n :: st) ws
  | 0, n, ws, st, _ => by
    simp [digits, run, step]
  | k + 1, n, ws, st, h => by
    unfold digits
    split
    · simp [run, step]
    · rw [run_digits k _ _ _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [Nat.pow_succ] at h)]
      have e1 : (4 * (n % base) + 1) % 4 = 1 := by omega
      have e2 : (4 * (n % base) + 1) / 4 = n % base := by omega
      simp only [run, List.foldl_cons, step, pushDigit, e1, e2, Nat.div_add_mod']

/-- **The words of a tree put the tree on the stack.** -/
theorem run_onto : ∀ (v : Val) (ws : List Nat) (st : List Val), run st (v.onto ws) = run (v :: st) ws
  | .num n, ws, st => run_digits _ _ _ _ lt_pow_digits
  | .con c fs, ws, st => by
    have e1 : (4 * c + 2) % 4 = 2 := by omega
    have e2 : (4 * c + 2) / 4 = c := by omega
    rw [Val.onto, run_onto fs]
    simp only [run, List.foldl_cons, step, pushCon, e1, e2]
  | .nil, ws, st => by simp [Val.onto, run, step]
  | .cons v vs, ws, st => by
    simp only [Val.onto, run_onto vs, run_onto v]
    simp [run, step, pushCons]

/-- The words of a list of trees. -/
def wordsOf : List Val → List Nat
  | [] => []
  | v :: vs => v.onto (wordsOf vs)

theorem run_wordsOf : ∀ (vs : List Val) (st : List Val), run st (wordsOf vs) = vs.reverse ++ st
  | [], st => rfl
  | v :: vs, st => by simp [wordsOf, run_onto, run_wordsOf vs]

/-- **Trees come back from their words.** -/
theorem parse_words (vs : List Val) : parse (wordsOf vs) = vs := by simp [parse, run_wordsOf]

/-- The numbers of the constructors are below `2^60`. -/
def Val.Small : Val → Prop
  | .num _ => True
  | .con c fs => c < base ∧ fs.Small
  | .nil => True
  | .cons v vs => v.Small ∧ vs.Small

theorem digits_small : ∀ (k n : Nat) (ws : List Nat), n < base ^ (k + 1) → (∀ w ∈ ws, w < 2 ^ 62) → ∀ w ∈ digits base k n ws, w < 2 ^ 62
  | 0, n, ws, h, hs => by
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · simp only [base] at h; omega
    · exact hs w hw
  | k + 1, n, ws, h, hs => by
    unfold digits
    split
    · rename_i hn
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · simp only [base] at hn; omega
      · exact hs w hw
    · refine digits_small k _ _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [Nat.pow_succ] at h) fun w hw => ?_
      rcases List.mem_cons.1 hw with rfl | hw
      · have : n % base < base := Nat.mod_lt _ (by decide)
        simp only [base] at this ⊢; omega
      · exact hs w hw

/-- **All words are below `2^62`**, for numbers of any size. -/
theorem onto_small : ∀ (v : Val) (ws : List Nat), v.Small → (∀ w ∈ ws, w < 2 ^ 62) → ∀ w ∈ v.onto ws, w < 2 ^ 62
  | .num n, ws, _, hs => digits_small _ _ _ lt_pow_digits hs
  | .con c fs, ws, h, hs => onto_small fs _ h.2 fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · have := h.1; simp only [base] at this; omega
      · exact hs w hw
  | .nil, ws, _, hs => fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact hs w hw
  | .cons v vs, ws, h, hs => onto_small vs _ h.2 <| onto_small v _ h.1 fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact hs w hw

/-! ## The program -/

/-- The operation that writes a word of the result. -/
abbrev opWrite : Nat := 3
/-- The operation that asks for the number of the words of the arguments. -/
abbrev opCount : Nat := 4
/-- The operation that asks for the next word of the arguments. -/
abbrev opRead : Nat := 5

/-- Writes the words, and goes on with `t`. -/
def write (ws : List Nat) (t : Tree) : Tree :=
  match ws with
  | [] => t
  | w :: ws => .op opWrite w fun _ => write ws t

/-- The end of a program: the words of the result and then 0, or 1 if the arguments are refused. -/
def finish : Option Val → Tree
  | some v => write v.words (.ret 0)
  | none => .ret 1

/-- Reads `n` words onto the stack. -/
def read (k : List Val → Tree) : Nat → List Val → Tree
  | 0, st => k st
  | n + 1, st => .op opRead n fun w => read k n (step st w)

/-- **A program with arguments**: `g` gets their trees, the last one first. -/
def entry (g : List Val → Option Val) : Tree := .op opCount 0 fun n => read (fun st => finish (g st)) n []

/-- **A closed value.** Nothing is read. -/
def value (v : Unit → Val) : Tree := finish (some (v ()))

/-- What the driver sees when a program ends with `r`. -/
def result : Option Val → List (Nat × Nat) × Option Nat
  | some v => (v.words.map fun w => (opWrite, w), some 0)
  | none => ([], some 1)

theorem write_trace (n : Nat) : ∀ ws : List Nat, (write ws (.ret n)).trace (ws.map fun _ => 0) = (ws.map fun w => (opWrite, w), some n)
  | [] => rfl
  | w :: ws => by simp [write, Tree.trace, write_trace n ws]

/-- The responses to a program that ends with `r`: 0 for each word that it writes. -/
def acks : Option Val → List Nat
  | some v => v.words.map fun _ => 0
  | none => []

theorem finish_trace : ∀ r : Option Val, (finish r).trace (acks r) = result r
  | some v => write_trace 0 v.words
  | none => rfl

/-- The operations by which `n` words are read. -/
def reads (n : Nat) : List (Nat × Nat) := (List.range n).reverse.map fun i => (opRead, i)

theorem read_trace (k : List Val → Tree) (rs : List Nat) : ∀ (ws : List Nat) (st : List Val),
    (read k ws.length st).trace (ws ++ rs) = (reads ws.length ++ ((k (run st ws)).trace rs).1, ((k (run st ws)).trace rs).2)
  | [], st => by simp [read, reads, run]
  | w :: ws, st => by
    simp [read, Tree.trace, read_trace k rs ws, reads, run, List.range_succ]

/-- **What a program with arguments does**: at the words of the trees `vs` it reads them, and writes the words of `g` at these trees. -/
theorem entry_trace (g : List Val → Option Val) (vs : List Val) :
    (entry g).trace ((wordsOf vs).length :: wordsOf vs ++ acks (g vs.reverse)) =
      ((opCount, 0) :: reads (wordsOf vs).length ++ (result (g vs.reverse)).1, (result (g vs.reverse)).2) := by
  simp [entry, Tree.trace, read_trace, run_wordsOf, finish_trace]

/-- **What a closed value does**: it writes its words. -/
theorem value_trace (v : Unit → Val) : (value v).trace (acks (some (v ()))) = result (some (v ())) := finish_trace _

/-! ## Reading a list of trees back from a tree -/

/-- The fields of a constructor as a list. -/
def Val.fields : Val → List Val
  | .cons v vs => v :: vs.fields
  | _ => []

theorem fields_list : ∀ vs : List Val, (Val.list vs).fields = vs
  | [] => rfl
  | v :: vs => by simp [Val.list, Val.fields, fields_list vs]

end Hydropus.Entry
