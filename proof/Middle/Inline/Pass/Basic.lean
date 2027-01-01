import Middle.Inline.Pass.Keep
import Middle.Inline.Pass.Names
import Middle.Inline.Pass.Obs
import Middle.Inline.Spec.Table

/-!
# Passes on λpure: the record, lists of passes, and rounds

* `Pass`: a name, one sentence, the function, and four theorems: every number of an observation stays (`keeps`), `wcheck` stays, no kernel without a model comes into a
  program that names none (`free`), and a bound on the number of declarations. The root is `mainName` and the builtins are `natPrimsB`, as in the end theorems.
* `Pass.checked`: the pass of any function with the first and the last theorem: a result that fails `wcheck`, or that names a kernel where the program did not, is not taken. So a pass that is justified by
  the checker `Hyd.chkDecl` and a pass with its own simulation have the same type.
* `Keep` (`Keep.lean`): the functions that every pass leaves as they are. There is **one list of passes for all programs**: for one without built-in data the set is
  empty, and for one with arrays or strings it has the functions of the interface (`Middle.Inline.Arr.keepOf`).
* `runPasses K ps ds`: the passes of the list, one after the other. **`runPasses_keeps`**, **`runPasses_returns`**, **`runPasses_wcheck`**, **`runPasses_size`** hold for
  every list and every set, so an end theorem does not change when a pass is added, moved or left out.
* `Rounds`: a list of passes that is repeated, with its stop condition. `Rounds.pass`: it is a pass again.
* `Item`, `itemsPasses`: a list with passes and rounds. `without`: the list without the passes of some names. `watchItems`: the same run, where an action sees each pass.

A new pass is a file of this directory with a definition of the type `Pass`, and a place in `Middle.Inline.Passes.items` (`List.lean`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Passes

open E2E.NatW (wcheck)

/-! ## The record -/

/-- What a pass can read and leave for the later ones. Nothing is proved about it: the theorems of a pass hold for every value. -/
structure Mem where
  /-- a number for new names, another one in each round -/
  round : Nat := 0
  /-- something was to move in this round (`push`, `direct`) -/
  moved : Bool := false
  /-- what `specialise` remembers of the rounds before -/
  copies : Spec.St := {}

/-- A bound on a number of declarations: `n + times * n + extra`. -/
structure Grow where
  times : Nat := 0
  extra : Nat := 0

def Grow.at (g : Grow) (n : Nat) : Nat := n + g.times * n + g.extra

/-- First `g`, then `h`. -/
def Grow.then (g h : Grow) : Grow := ⟨g.times + h.times + h.times * g.times, g.extra + h.times * g.extra + h.extra⟩

theorem Grow.at_then (g h : Grow) (n : Nat) : (g.then h).at n = h.at (g.at n) := by
  simp only [Grow.at, Grow.then]; ring

theorem Grow.le_at (g : Grow) (n : Nat) : n ≤ g.at n := by simp only [Grow.at]; omega

theorem Grow.at_mono (g : Grow) {m n : Nat} (h : m ≤ n) : g.at m ≤ g.at n := by
  simp only [Grow.at]
  have := Nat.mul_le_mul_left g.times h
  omega

/-- **A pass on λpure.** The set `K` says which functions it leaves as they are. This is no theorem and no theorem needs it: `keeps`, `wcheck` and `size` hold for every
set. With a wrong set the linking fails. -/
structure Pass where
  name : String
  /-- What it does, in one sentence. -/
  doc : String
  run : Keep → Mem → Ds → Ds × Mem
  /-- Every number of an observation is the same after the pass; for the closure itself: the program returns the same number (`Keeps.returns`). -/
  keeps : ∀ K s ds, Keeps ds (run K s ds).1
  /-- The condition of the reference counting stays. -/
  wcheck : ∀ K s ds, wcheck ds = true → wcheck (run K s ds).1 = true
  /-- The pass brings no kernel without a model into a program that names none (`Names.lean`). -/
  free : ∀ K s ds, freeDs ds = true → freeDs (run K s ds).1 = true
  /-- The bound on the number of declarations. -/
  grow : Grow := {}
  size : ∀ K s ds, (run K s ds).1.size ≤ grow.at ds.size

/-- **The pass of a function**: the result is taken if it passes `wcheck` and brings no kernel without a model into the program. -/
def Pass.checked (name doc : String) (f : Keep → Mem → Ds → Ds × Mem) (keeps : ∀ K s ds, Keeps ds (f K s ds).1) (grow : Grow := {})
    (size : ∀ K s ds, (f K s ds).1.size ≤ grow.at ds.size) : Pass where
  name := name
  doc := doc
  run K s ds := let r := f K s ds; if E2E.NatW.wcheck r.1 && (freeDs r.1 || !freeDs ds) then r else (ds, s)
  keeps K s ds := by
    dsimp only
    split
    · exact keeps K s ds
    · exact .refl ds
  wcheck K s ds h := by
    dsimp only
    split
    · rename_i h'
      exact (Bool.and_eq_true_iff.1 h').1
    · exact h
  free K s ds h := by
    dsimp only
    split
    · rename_i h'
      simpa [h] using (Bool.and_eq_true_iff.1 h').2
    · exact h
  grow := grow
  size K s ds := by
    dsimp only
    split
    · exact size K s ds
    · exact grow.le_at _

/-- `Pass.checked` for a function that does not read the state. -/
def Pass.pure (name doc : String) (f : Keep → Ds → Ds) (keeps : ∀ K ds, Keeps ds (f K ds)) (grow : Grow := {})
    (size : ∀ K ds, (f K ds).size ≤ grow.at ds.size) : Pass :=
  .checked name doc (fun K s ds => (f K ds, s)) (fun K _ => keeps K) grow (fun K _ => size K)

/-! ## A list of passes -/

/-- The passes, one after the other; `watch` runs a single pass. -/
def runWith {m : Type → Type} [Monad m] (watch : Pass → Mem → Ds → m (Ds × Mem)) : List Pass → Mem → Ds → m (Ds × Mem)
  | .nil, s, ds => Pure.pure (ds, s)
  | .cons p ps, s, ds => watch p s ds >>= fun r => runWith watch ps r.2 r.1

/-- The passes of the list, one after the other. -/
def runList (K : Keep) (ps : List Pass) (s : Mem) (ds : Ds) : Ds × Mem := runWith (m := Id) (fun p => p.run K) ps s ds

theorem runList_nil (K : Keep) (s : Mem) (ds : Ds) : runList K .nil s ds = (ds, s) := rfl

theorem runList_cons (K : Keep) (p : Pass) (ps : List Pass) (s : Mem) (ds : Ds) :
    runList K (.cons p ps) s ds = runList K ps (p.run K s ds).2 (p.run K s ds).1 := rfl

/-- **The program after the passes of the list**, where the functions of `K` stay. -/
def runPasses (K : Keep) (ps : List Pass) (ds : Ds) : Ds := (runList K ps {} ds).1

/-- The bound of a list. -/
def growOf : List Pass → Grow
  | .nil => {}
  | .cons p ps => p.grow.then (growOf ps)

theorem runList_keeps (K : Keep) : ∀ (ps : List Pass) (s : Mem) (ds : Ds), Keeps ds (runList K ps s ds).1
  | .nil, _, ds => .refl ds
  | .cons p ps, s, ds => (p.keeps K s ds).trans (runList_keeps K ps _ _)

theorem runList_wcheck (K : Keep) : ∀ (ps : List Pass) (s : Mem) (ds : Ds), wcheck ds = true → wcheck (runList K ps s ds).1 = true
  | .nil, _, _, h => h
  | .cons p ps, s, ds, h => runList_wcheck K ps _ _ (p.wcheck K s ds h)

theorem runList_free (K : Keep) : ∀ (ps : List Pass) (s : Mem) (ds : Ds), freeDs ds = true → freeDs (runList K ps s ds).1 = true
  | .nil, _, _, h => h
  | .cons p ps, s, ds, h => runList_free K ps _ _ (p.free K s ds h)

theorem runList_size (K : Keep) : ∀ (ps : List Pass) (s : Mem) (ds : Ds), (runList K ps s ds).1.size ≤ (growOf ps).at ds.size
  | .nil, _, ds => Grow.le_at _ _
  | .cons p ps, s, ds => by
    rw [growOf, Grow.at_then]
    exact Nat.le_trans (runList_size K ps _ _) (Grow.at_mono _ (p.size K s ds))

/-- **Every list of passes keeps the numbers of observations**, for every set `K`. -/
theorem runPasses_keeps (K : Keep) (ps : List Pass) (ds : Ds) : Keeps ds (runPasses K ps ds) := runList_keeps K ps {} ds

/-- **Every list of passes keeps the number that the program returns**, for every set `K`. -/
theorem runPasses_returns (K : Keep) (ps : List Pass) {ds : Ds} {n : Nat} (h : Returns ds n) : Returns (runPasses K ps ds) n :=
  (runPasses_keeps K ps ds).returns h

/-- **Every list of passes keeps `wcheck`**, for every set `K`. -/
theorem runPasses_wcheck (K : Keep) (ps : List Pass) {ds : Ds} (h : wcheck ds = true) : wcheck (runPasses K ps ds) = true := runList_wcheck K ps {} ds h

/-- **No list of passes brings a kernel without a model into a program that names none**, for every set `K`. -/
theorem runPasses_free (K : Keep) (ps : List Pass) {ds : Ds} (h : freeDs ds = true) : freeDs (runPasses K ps ds) = true := runList_free K ps {} ds h

/-- **The number of declarations after the passes**, for every set `K`. -/
theorem runPasses_size (K : Keep) (ps : List Pass) (ds : Ds) : (runPasses K ps ds).size ≤ (growOf ps).at ds.size := runList_size K ps {} ds

/-! ## Rounds -/

/-- What follows a round. -/
inductive Next where
  /-- the next round, if there is one -/
  | again
  /-- the end, with the result of this round -/
  | done
  /-- the end, with the program before this round -/
  | back

/-- **Passes that are repeated.** -/
structure Rounds where
  name : String
  doc : String
  /-- the greatest number of rounds -/
  max : Nat
  /-- the last round has the number `first`, the one before it `first + 1`, … -/
  first : Nat := 0
  /-- a round begins only if this holds for the program -/
  start : Keep → Ds → Bool := fun _ _ => true
  /-- what follows a round: from what the passes have left, and the programs before and after it -/
  next : Keep → Mem → Ds → Ds → Next := fun _ _ _ _ => .again
  body : List Pass

/-- The rounds, `n` at most. -/
def Rounds.loop {m : Type → Type} [Monad m] (r : Rounds) (K : Keep) (watch : Pass → Mem → Ds → m (Ds × Mem)) : Nat → Mem → Ds → m Ds
  | 0, _, ds => Pure.pure ds
  | n + 1, s, ds =>
    if r.start K ds then
      runWith watch r.body { s with round := n + r.first, moved := false } ds >>= fun q =>
        match r.next K q.2 ds q.1 with
        | .again => Rounds.loop r K watch n q.2 q.1
        | .done => Pure.pure q.1
        | .back => Pure.pure ds
    else Pure.pure ds

/-- The bound of `n` rounds. -/
def growN (g : Grow) : Nat → Grow
  | 0 => {}
  | n + 1 => g.then (growN g n)

/-- What the rounds keep if every pass keeps it. -/
theorem Rounds.loop_ind (r : Rounds) (K : Keep) {M : Nat → Ds → Ds → Prop} (h0 : ∀ n ds, M n ds ds)
    (h1 : ∀ n s ds, M (n + 1) ds (runList K r.body s ds).1)
    (h2 : ∀ n s ds ds', M n (runList K r.body s ds).1 ds' → M (n + 1) ds ds') :
    ∀ (n : Nat) (s : Mem) (ds : Ds), M n ds (Rounds.loop (m := Id) r K (fun p => p.run K) n s ds)
  | 0, _, ds => h0 0 ds
  | n + 1, s, ds => by
    unfold Rounds.loop
    split
    · show M (n + 1) ds (match r.next K (runList K r.body { s with round := n + r.first, moved := false } ds).2 ds
          (runList K r.body { s with round := n + r.first, moved := false } ds).1 with
        | .again => Rounds.loop (m := Id) r K (fun p => p.run K) n (runList K r.body { s with round := n + r.first, moved := false } ds).2
            (runList K r.body { s with round := n + r.first, moved := false } ds).1
        | .done => (runList K r.body { s with round := n + r.first, moved := false } ds).1
        | .back => ds)
      split
      · exact h2 n _ ds _ (Rounds.loop_ind r K h0 h1 h2 n _ _)
      · exact h1 n _ ds
      · exact h0 _ ds
    · exact h0 _ ds

/-- **The rounds are a pass.** The passes before and after them do not see what they remember. -/
def Rounds.pass (r : Rounds) : Pass where
  name := r.name
  doc := r.doc
  run K s ds := (Rounds.loop (m := Id) r K (fun p => p.run K) r.max {} ds, s)
  keeps K _ ds := r.loop_ind K (M := fun _ => Keeps) (fun _ => .refl) (fun _ => runList_keeps K r.body)
    (fun _ s ds _ h => (runList_keeps K r.body s ds).trans h) _ _ ds
  wcheck K _ ds := r.loop_ind K (M := fun _ d d' => wcheck d = true → wcheck d' = true) (fun _ _ h => h) (fun _ => runList_wcheck K r.body)
    (fun _ s ds _ h h' => h (runList_wcheck K r.body s ds h')) _ _ ds
  free K _ ds := r.loop_ind K (M := fun _ d d' => freeDs d = true → freeDs d' = true) (fun _ _ h => h) (fun _ => runList_free K r.body)
    (fun _ s ds _ h h' => h (runList_free K r.body s ds h')) _ _ ds
  grow := growN (growOf r.body) r.max
  size K _ ds := r.loop_ind K (M := fun n d d' => d'.size ≤ (growN (growOf r.body) n).at d.size) (fun _ _ => Grow.le_at _ _)
    (fun n s ds => by rw [growN, Grow.at_then]; exact Nat.le_trans (runList_size K r.body s ds) (Grow.le_at _ _))
    (fun n s ds ds' h => by rw [growN, Grow.at_then]; exact Nat.le_trans h (Grow.at_mono _ (runList_size K r.body s ds))) _ _ ds

/-! ## Passes and rounds in one list -/

/-- An entry of the list of the optimiser. -/
inductive Item where
  | one (p : Pass)
  | rounds (r : Rounds)

def Item.pass : Item → Pass
  | .one p => p
  | .rounds r => r.pass

def itemsPasses (is : List Item) : List Pass := is.map Item.pass

/-- The names in the list, with those inside of the rounds. -/
def Item.names : Item → List String
  | .one p => .cons p.name .nil
  | .rounds r => .cons r.name (r.body.map (·.name))

/-- **The list without the passes of the names `out`**, also in the rounds. Rounds without a pass go. -/
def without (out : List String) (is : List Item) : List Item :=
  is.filterMap fun
    | .one p => if out.contains p.name then none else some (.one p)
    | .rounds r =>
      let body := r.body.filter fun p => !out.contains p.name
      if out.contains r.name || body.isEmpty then none else some (.rounds { r with body })

/-- **The run of the list, where `watch` sees each pass**, also those inside of the rounds: for the counts and times (`Stats.lean`). With `Pass.run` for `watch` it is
`runPasses` (`watchItems_run`). -/
def watchItems {m : Type → Type} [Monad m] (K : Keep) (watch : Pass → Mem → Ds → m (Ds × Mem)) : List Item → Mem → Ds → m Ds
  | .nil, _, ds => Pure.pure ds
  | .cons (.one p) is, s, ds => watch p s ds >>= fun r => watchItems K watch is r.2 r.1
  | .cons (.rounds r) is, s, ds => Rounds.loop r K watch r.max {} ds >>= fun ds' => watchItems K watch is s ds'

theorem watchItems_run (K : Keep) : ∀ (is : List Item) (s : Mem) (ds : Ds),
    watchItems (m := Id) K (fun p => p.run K) is s ds = (runList K (itemsPasses is) s ds).1
  | .nil, _, _ => rfl
  | .cons (.one p) is, s, ds => watchItems_run K is (p.run K s ds).2 (p.run K s ds).1
  | .cons (.rounds r) is, s, ds => watchItems_run K is s (Rounds.loop (m := Id) r K (fun p => p.run K) r.max {} ds)

end Middle.Inline.Passes
