import Middle.Inline.Pass.Inline
import Middle.Inline.Pass.Joins
import Middle.Inline.Pass.Contify
import Middle.Inline.Pass.Shrink
import Middle.Inline.Pass.Cse
import Middle.Inline.Pass.SelfTail
import Middle.Inline.Pass.Push
import Middle.Inline.Pass.Known
import Middle.Inline.Pass.Direct
import Middle.Inline.Pass.Arity
import Middle.Inline.Pass.Specialise
import Middle.Inline.Pass.Params
import Middle.Inline.Pass.Sink
import Middle.Inline.Pass.Trap
import Middle.Inline.Pass.Cut
import Middle.Inline.Pass.Unread
import Middle.Inline.Pass.Kern

/-!
# The list of the passes

`items n o`: the optimiser with `n` rounds of copies and the options `o`, in the order of the run. It is the list for every program: `K` is the set of functions that stay.

1. `unread`, which does nothing for a program without built-in data (`runPasses_items_empty`), `kernels`, which comes early so that the optimiser can inline the two functions that it
   adds, and `reduce`.
2. The rounds `moves`, three at most: `inline`, `joins`, `shrink`, `push`, `known`, `direct`. They end where nothing moves, with the program before the last round. They come before the copies: they make calls of
   known functions, which the copies then see. After the copies, `binom` has 20 % more calls and 4593 partial applications instead of 2, and `calendar` 3 % more calls.
3. The rounds `copies`, `n` at most: `inline`, `joins`, `shrink`, `push`, `arity`, `specialise`. `inline` makes new partial applications known: it puts a function that only builds closures in the place of its
   call. `arity` does the same for a function that matches first. The copies make new calls with known functions. No round begins without a partial application in the program, and none comes
   after a round that makes no copy and leaves the size of the program and the numbers of partial applications and closure calls as they were (`Spec.shape`).
4. `params`, then the optimiser: the rounds `simplify`, three at most (`inline`, `joins`, `shrink`), then `cse`, `joins`, `cse`, and `selftail`. Nothing is shared before the last
   `inline`, so sharing does not change what is inlined (`Hyd.inlineOpts`).
5. `sink`, with `selftail` again, and `merge`.

With `joinCall`, `contify` stands between `joins` and `shrink` in the three groups of rounds.

With `n = 0` there are only `unread`, `kernels`, `reduce` and the optimiser. `backItems`: `trap` and `cut`, after the optimiser.

**No theorem depends on this list**: `runPasses_returns`, `runPasses_wcheck` and `runPasses_size` hold for every list.
-/

open Lean Lean.Compiler.LCNF
open Middle.M4 (PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- The program has a partial application in a function that `main` needs, outside of `K`. -/
def papsLeft (K : Keep) (ds : Ds) : Bool := (Hyd.Opt.prune mainName (others K ds)).any fun d => match d.value with
  | .code b => Spec.hasPap b
  | _ => false

/-- `inline`, `joins`, `shrink`, before the passes `ps`: one round. With `joinCall`, `contify` comes after `joins`, which has put the ends of the branches in the form that it looks for, and
before `shrink`, which gives the variables of the new join points names of their own. -/
def simplifyThen (o : Hyd.Opt.Opts) (ps : List Pass) : List Pass :=
  .cons (inline o) (.cons (joins o) ((if o.joinCall then .cons (contify o) .nil else .nil) ++ .cons (shrink o) ps))

/-- The rounds that move applications to the jumps, and take objects instead of copies. -/
def movesRounds (o : Hyd.Opt.Opts) : Rounds where
  name := "moves"
  doc := "Rounds that make known calls direct and take an object instead of its copy, three at most, while something moves."
  max := 3
  next _ s _ _ := if s.moved then .again else .back
  body := simplifyThen { o with clos := true } ((if o.push then .cons push .nil else .nil) ++ (if o.known then .cons known .nil else .nil) ++ .cons direct .nil)

/-- The rounds of copies for function arguments, `n` at most. The numbers for new names begin with 100: those of `moves` are smaller. -/
def copiesRounds (n : Nat) (o : Hyd.Opt.Opts := {}) : Rounds where
  name := "copies"
  doc := s!"Rounds that make copies of functions for known function arguments, {n} at most, while there are partial applications and something changes."
  max := n
  first := 100
  start := papsLeft
  next K s before after :=
    if s.copies.T.isEmpty && Spec.shape mainName (others K before) == Spec.shape mainName (others K after) then .done else .again
  body := simplifyThen { o with clos := true } (.cons push (.cons arity (.cons specialise .nil)))

/-- The rounds of `inline`, `joins` and `shrink`, `o.rounds` at most. -/
def simplifyRounds (o : Hyd.Opt.Opts) : Rounds where
  name := "simplify"
  doc := s!"Rounds that inline small functions, copy small join points and reduce, {o.rounds} at most, while the shape of the program changes."
  max := o.rounds
  next K _ before after := if Hyd.Opt.settled mainName (others K before) (others K after) then .done else .again
  body := simplifyThen o .nil

/-- The checked optimiser (`Hyd.optRounds`). -/
def optItems (o : Hyd.Opt.Opts) : List Item :=
  .cons (.rounds (simplifyRounds o)) ((if o.cse then .cons (.one (cse o)) (.cons (.one (joins o)) (.cons (.one (cse o)) .nil)) else .nil) ++ .cons (.one selftail) .nil)

/-- The optimiser after `unread`. -/
def mainItems (n : Nat) (o : Hyd.Opt.Opts) : List Item :=
  if n = 0 then .cons (.one kernels) (.cons (.one reduce) (optItems o)) else
    .cons (.one kernels) <| .cons (.one reduce) ((if o.push || o.known then .cons (.rounds (movesRounds o)) .nil else .nil) ++
      .cons (.rounds (copiesRounds n o)) (.cons (.one params) (optItems o ++
        (if o.sink then .cons (.one sink) (.cons (.one selftail) .nil) else .nil) ++ .cons (.one merge) .nil)))

/-- **The optimiser**, with `n` rounds of copies. -/
def items (n : Nat) (o : Hyd.Opt.Opts) : List Item := .cons (.one unread) (mainItems n o)

/-- For a program without built-in data, `unread` changes nothing. -/
theorem runPasses_items_empty (n : Nat) (o : Hyd.Opt.Opts) (ds : Ds) :
    runPasses {} (itemsPasses (items n o)) ds = runPasses {} (itemsPasses (mainItems n o)) ds := by
  show (runList {} (.cons unread (itemsPasses (mainItems n o))) {} ds).1 = _
  rw [runList_cons, unread_empty]
  rfl

/-- The passes after the optimiser. -/
def backItems (trapOn cutOn : Bool) : List Item :=
  (if trapOn then .cons (.one trap) .nil else .nil) ++ (if cutOn then .cons (.one cut) .nil else .nil)

/-- **The default list of the optimiser.** -/
def defaultPasses (n : Nat) (o : Hyd.Opt.Opts) : List Pass := itemsPasses (items n o)

end Middle.Inline.Passes
