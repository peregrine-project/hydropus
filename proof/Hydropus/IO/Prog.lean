/-!
# Input and output as a tree

A program is a tree: a result, or an operation with a continuation. The operation is a code and a number, the response is a number.

* `Tree`, `Tree.trace`: the tree, and what it does at a list of responses: its operations in order, and its result.
* `Prog`: the monad in which programs are written. **Its bind is not recursive**: the program gets its continuation. The bind of the free monad
  (`Free.bind`) is a recursion over a tree, whose induction hypothesis takes the response as an argument, and the front refuses this recursor.
* `kit`: what is compiled. A driver outside the module gets the tree and two functions on it from one closure, by the numbers 0, 1 and 2. It calls
  closures and reads numbers, and does not read the layout of a constructor.
* `foldRead`: a loop over an input of any length, the shape of a hash of a message.
* `opPut`, `opGet`, `opGetEnd`: the codes of the operations that the driver performs.

This file imports nothing, so a program that uses it can be compiled by both fronts.
-/

namespace Hydropus.IO

/-- A program as a tree. -/
inductive Tree where
  /-- The program ends with the number `n`. -/
  | ret (n : Nat)
  /-- The program asks for the operation `code` at the number `arg` and goes on with the response. -/
  | op (code arg : Nat) (k : Nat → Tree)

/-- **What a tree does at the responses `rs`**: the operations in order, and the result, if it is reached. Without a response the last operation is
asked and not answered. Responses after the end are not used. -/
def Tree.trace : Tree → List Nat → List (Nat × Nat) × Option Nat
  | .ret n, _ => ([], some n)
  | .op c a _, [] => ([(c, a)], none)
  | .op c a k, r :: rs => ((c, a) :: ((k r).trace rs).1, ((k r).trace rs).2)

/-! ## Programs -/

/-- A program with a result of the type `α`, as a function of its continuation. -/
def Prog (α : Type) : Type := (α → Tree) → Tree

instance : Monad Prog where
  pure a := fun k => k a
  bind m f := fun k => m fun a => f a k

/-- The operation `code` at `arg`, with a number as response. -/
def Prog.call (code arg : Nat) : Prog Nat := fun k => .op code arg k

/-- The tree of a program. -/
def Prog.tree (p : Prog Nat) : Tree := p .ret

/-- The operations of the template `FreeIO.lean`. A program written against this class runs in Lean's `IO` too. -/
class MonadNatIO (m : Type → Type) where
  putNat : Nat → m Unit
  getNat : m Nat

/-! ### The codes of the operations

The driver `runtime/hydropus_io.c` knows these three, and stops at any other code. -/

/-- Prints the argument. The response is 0. -/
abbrev opPut : Nat := 0

/-- Reads a number, which is the response. At the end of the input there is no response, and the program stops. The argument is not used. -/
abbrev opGet : Nat := 1

/-- Reads a number `n` or finds the end of the input: the response is `n + 1`, and 0 at the end. The argument is not used. -/
abbrev opGetEnd : Nat := 2

/-- `putNat` is `opPut` and ignores its response, `getNat` is `opGet`. -/
instance : MonadNatIO Prog where
  putNat n := fun k => .op opPut n fun _ => k ()
  getNat := fun k => .op opGet 0 k

/-! ## What is compiled -/

/-- What a driver asks about a node: at 0 its kind (0 for a result, `code + 1` for an operation), else its number. -/
def Tree.ask : Tree → Nat → Nat
  | .ret _, 0 => 0
  | .ret n, _ + 1 => n
  | .op c _ _, 0 => c + 1
  | .op _ a _, _ + 1 => a

/-- The tree after a response. **The last argument is not used.** It gives `next` one argument more than `ask`. The driver in C and the statements of `kit`
pass it, so it stays, although no check needs it any more. -/
def Tree.next : Tree → Nat → Nat → Tree
  | .ret n, _, _ => .ret n
  | .op _ _ k, r, _ => k r

/-- The type of `kit` at an index. -/
def Kit : Nat → Type
  | 0 => Tree
  | 1 => Tree → Nat → Nat
  | _ + 2 => Tree → Nat → Nat → Tree

/-- **The term that is compiled for the tree `t`**: `t`, `Tree.ask` and `Tree.next` in one closure. -/
def kit (t : Tree) : (i : Nat) → Kit i
  | 0 => t
  | 1 => Tree.ask
  | _ + 2 => Tree.next

/-- What a driver finds that knows a tree only through `ask` and `next`. -/
def askTrace (ask : Tree → Nat → Nat) (next : Tree → Nat → Nat → Tree) : Tree → List Nat → List (Nat × Nat) × Option Nat
  | t, [] => if ask t 0 = 0 then ([], some (ask t 1)) else ([(ask t 0 - 1, ask t 1)], none)
  | t, r :: rs =>
    if ask t 0 = 0 then ([], some (ask t 1))
    else ((ask t 0 - 1, ask t 1) :: (askTrace ask next (next t r 0) rs).1, (askTrace ask next (next t r 0) rs).2)

/-- **The two functions show all that a tree does.** -/
theorem askTrace_eq : ∀ (rs : List Nat) (t : Tree), askTrace (kit t 1) (kit t 2) (kit t 0) rs = t.trace rs := by
  have key : ∀ (rs : List Nat) (t : Tree), askTrace Tree.ask Tree.next t rs = t.trace rs := by
    intro rs
    induction rs with
    | nil => intro t; cases t <;> simp [askTrace, Tree.trace, Tree.ask]
    | cons r rs ih => intro t; cases t <;> simp [askTrace, Tree.trace, Tree.ask, Tree.next, ih]
  exact fun rs t => key rs t

/-! ## An input of any length -/

/-- `n` rounds: ask for a number with the operation `code`, and step the state. -/
def foldRead {σ : Type} (code : Nat) (f : σ → Nat → σ) : Nat → σ → Prog σ
  | 0, s => pure s
  | n + 1, s => do
    let w ← Prog.call code n
    foldRead code f n (f s w)

/-- **At the numbers `ws` the loop asks once for each of them and goes on with the fold.** For a hash `f` is the compression function, `ws` are the
blocks after padding, and `k` writes the digest. -/
theorem foldRead_trace {σ : Type} (code : Nat) (f : σ → Nat → σ) (k : σ → Tree) (rs : List Nat) :
    ∀ (ws : List Nat) (s : σ),
      ((foldRead code f ws.length s) k).trace (ws ++ rs) =
        (((List.range ws.length).reverse.map fun i => (code, i)) ++ ((k (ws.foldl f s)).trace rs).1, ((k (ws.foldl f s)).trace rs).2) := by
  intro ws
  induction ws with
  | nil => intro s; simp [foldRead, pure]
  | cons w ws ih =>
    intro s
    have h := ih (f s w)
    simp only [List.length_cons, foldRead, bind, Prog.call, List.cons_append, Tree.trace, h, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.foldl_cons]

end Hydropus.IO
