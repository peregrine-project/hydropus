import Hydropus.IO.Algebra

/-!
# Environments

An environment answers the operations of a program. It has a state `σ` and is a function `σ → ℕ → ℕ → ℕ × σ`: a coalgebra on `σ` for the functor
`X ↦ (ℕ × ℕ → ℕ × X)`, a Mealy machine with operations as input and responses as output. Its answer may depend on all operations before, so it may adapt to the
program. Equivalently it is a handler in the state monad (`Tree.play_interp`).

* `Tree.play`: a program against an environment. A tree is an element of an initial algebra and the environment is a coalgebra of the dual functor, so the run is a recursion
  over the tree, and it ends.
* `Tree.trace_play`: **the run is `Tree.trace` at the list of responses that the environment gave**, and `Env.answer_play`: these are its responses
  to these operations. The run is the one point where the two sides agree.
* `Tree.forall_env`: **a statement for all lists of responses holds for every environment**, also one that adapts. This is the form of `tree_correct`, whose list `rs` is any
  list. `Tree.forall_env_iff`: for runs that reach a result nothing is lost either, since a list is an environment (`Env.ofList`).
* `Tree.Plays`: the same for a relation, that is, an environment that may choose, or refuse to answer. `Tree.Plays.trace`: each of its runs, also a run that
  waits for a response for ever, is `Tree.trace` at its responses.

**What this does not say.** The driver of `tree_correct` gets the list `rs` before the run. For an adaptive environment the theorem is used at the list that this environment gives
to the source; `Env.answer_play` says that the environment gives the same list to every program with the same operations in the same order.
-/

namespace Hydropus.IO

/-- **An environment with states in `σ`**: in the state `s` it answers the operation `code` at `arg` with a number and goes to a new state. -/
abbrev Env (σ : Type) : Type := σ → Nat → Nat → Nat × σ

/-- What a run shows: its operations, the responses, the result and the last state of the environment. -/
structure Play (σ : Type) where
  ops : List (Nat × Nat)
  responses : List Nat
  result : Nat
  state : σ

/-- **The run of a tree against an environment.** -/
def Tree.play {σ : Type} (e : Env σ) : Tree → σ → Play σ
  | .ret n, s => ⟨[], [], n, s⟩
  | .op c a k, s =>
    let p := (k (e s c a).1).play e (e s c a).2
    ⟨(c, a) :: p.ops, (e s c a).1 :: p.responses, p.result, p.state⟩

/-- **A run against an environment is `Tree.trace` at the responses of the run.** -/
theorem Tree.trace_play {σ : Type} (e : Env σ) (t : Tree) (s : σ) : t.trace (t.play e s).responses = ((t.play e s).ops, some (t.play e s).result) := by
  induction t generalizing s with
  | ret n => rfl
  | op c a k ih => simp [Tree.play, Tree.trace, ih]

/-- The responses of the environment to a list of operations, and its state after them. -/
def Env.answer {σ : Type} (e : Env σ) : List (Nat × Nat) → σ → List Nat × σ
  | [], s => ([], s)
  | (c, a) :: ops, s => ((e s c a).1 :: (e.answer ops (e s c a).2).1, (e.answer ops (e s c a).2).2)

/-- **The responses of a run are those of the environment to its operations**, and so is the last state: the environment sees the program only by its operations. -/
theorem Env.answer_play {σ : Type} (e : Env σ) (t : Tree) (s : σ) : e.answer (t.play e s).ops s = ((t.play e s).responses, (t.play e s).state) := by
  induction t generalizing s with
  | ret n => rfl
  | op c a k ih => simp [Tree.play, Env.answer, ih]

/-- **The run is the only pair on which program and environment agree.** If the tree gives the operations `ops` and the result `n` at the responses that the environment gives
to `ops`, then this is the run. -/
theorem Tree.play_unique {σ : Type} (e : Env σ) (t : Tree) (s : σ) {ops : List (Nat × Nat)} {n : Nat}
    (h : t.trace (e.answer ops s).1 = (ops, some n)) : t.play e s = ⟨ops, (e.answer ops s).1, n, (e.answer ops s).2⟩ := by
  induction t generalizing s ops with
  | ret m =>
    simp only [Tree.trace, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | op c a k ih =>
    cases ops with
    | nil => simp [Env.answer, Tree.trace] at h
    | cons o ops =>
      obtain ⟨c', a'⟩ := o
      simp only [Env.answer, Tree.trace, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      have := ih _ (e s c a).2 (Prod.ext h1 h2)
      simp [Tree.play, Env.answer, this]

/-! ## The link to the free monad -/

/-- **An environment is a handler in the state monad, and the run is the interpretation**, the morphism of the universal property. The log of operations and
responses is what `Tree.play` adds. -/
theorem Tree.play_interp {σ : Type} (e : Env σ) (t : Tree) (s : σ) :
    ((Free.ofTree t).interp (m := StateM σ) (fun c a s => e s c a) s) = ((t.play e s).result, (t.play e s).state) := by
  induction t generalizing s with
  | ret n => rfl
  | op c a k ih => exact ih _ _

/-! ## From lists to environments -/

/-- **What holds for every list of responses holds for every environment.** `P rs out` is a statement on the responses and on the operations with the result, as in
`tree_correct`. -/
theorem Tree.forall_env (t : Tree) (P : List Nat → List (Nat × Nat) × Option Nat → Prop) (h : ∀ rs, P rs (t.trace rs)) {σ : Type} (e : Env σ) (s : σ) :
    P (t.play e s).responses ((t.play e s).ops, some (t.play e s).result) := t.trace_play e s ▸ h _

/-- A list as an environment: its state is the rest of the list, and after the end it answers 0. -/
def Env.ofList : Env (List Nat)
  | [], _, _ => (0, [])
  | r :: rs, _, _ => (r, rs)

/-- **At a list that reaches a result, the run against the list is `Tree.trace`.** The state at the end is the part of the list that is not used. -/
theorem Tree.play_ofList (t : Tree) (rs : List Nat) {ops : List (Nat × Nat)} {n : Nat} (h : t.trace rs = (ops, some n)) :
    (t.play Env.ofList rs).ops = ops ∧ (t.play Env.ofList rs).result = n ∧
      (t.play Env.ofList rs).responses ++ (t.play Env.ofList rs).state = rs := by
  induction t generalizing rs ops with
  | ret m =>
    simp only [Tree.trace, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | op c a k ih =>
    cases rs with
    | nil => simp [Tree.trace] at h
    | cons r rs =>
      simp only [Tree.trace, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨h3, h4, h5⟩ := ih r rs (Prod.ext rfl h2)
      refine ⟨?_, h4, congrArg (r :: ·) h5⟩
      show (c, a) :: ((k r).play Env.ofList rs).ops = _
      rw [h3]

/-- **All lists that reach a result, or all environments: the same statement**, for a statement on the operations and the result. -/
theorem Tree.forall_env_iff (t : Tree) (P : List (Nat × Nat) → Nat → Prop) :
    (∀ rs ops n, t.trace rs = (ops, some n) → P ops n) ↔ ∀ (σ : Type) (e : Env σ) (s : σ), P (t.play e s).ops (t.play e s).result := by
  constructor
  · exact fun h σ e s => h _ _ _ (t.trace_play e s)
  · intro h rs ops n hr
    obtain ⟨h1, h2, -⟩ := t.play_ofList rs hr
    exact h1 ▸ h2 ▸ h _ Env.ofList rs

/-! ## Environments that choose -/

/-- An environment as a relation: in the state `s` it may answer the operation `code` at `arg` with `r` and go to `s'`. It may have many answers, or none. -/
abbrev EnvRel (σ : Type) : Type := σ → Nat → Nat → Nat → σ → Prop

/-- **The runs of a tree against such an environment**, up to a result (`some n`) or up to an operation that is not answered (`none`). The state is the last
one. A run may stop at each operation, also if the environment has an answer: these are the prefixes of the runs. -/
inductive Tree.Plays {σ : Type} (R : EnvRel σ) : Tree → σ → List (Nat × Nat) → List Nat → Option Nat → σ → Prop
  | ret (n : Nat) (s : σ) : Plays R (.ret n) s [] [] (some n) s
  | wait (c a : Nat) (k : Nat → Tree) (s : σ) : Plays R (.op c a k) s [(c, a)] [] none s
  | step {c a r : Nat} {k : Nat → Tree} {s s' s'' : σ} {ops : List (Nat × Nat)} {rs : List Nat} {res : Option Nat} :
      R s c a r s' → Plays R (k r) s' ops rs res s'' → Plays R (.op c a k) s ((c, a) :: ops) (r :: rs) res s''

/-- **Every run is `Tree.trace` at its responses.** -/
theorem Tree.Plays.trace {σ : Type} {R : EnvRel σ} {t : Tree} {s s' : σ} {ops : List (Nat × Nat)} {rs : List Nat} {res : Option Nat}
    (h : t.Plays R s ops rs res s') : t.trace rs = (ops, res) := by
  induction h with
  | ret n s => rfl
  | wait c a k s => rfl
  | step _ _ ih => simp [Tree.trace, ih]

/-- **What holds for every list of responses holds for every run against a relation.** -/
theorem Tree.forall_rel (t : Tree) (P : List Nat → List (Nat × Nat) × Option Nat → Prop) (h : ∀ rs, P rs (t.trace rs)) {σ : Type} {R : EnvRel σ} {s s' : σ}
    {ops : List (Nat × Nat)} {rs : List Nat} {res : Option Nat} (hp : t.Plays R s ops rs res s') : P rs (ops, res) := hp.trace ▸ h rs

/-- **For the graph of a function the run with a result is `Tree.play`**, so the two notions agree. -/
theorem Tree.plays_graph {σ : Type} (e : Env σ) (t : Tree) (s s' : σ) (ops : List (Nat × Nat)) (rs : List Nat) (n : Nat) :
    t.Plays (fun s c a r s' => e s c a = (r, s')) s ops rs (some n) s' ↔ t.play e s = ⟨ops, rs, n, s'⟩ := by
  constructor
  · intro h
    generalize hres : some n = res at h
    induction h with
    | ret m s => cases hres; rfl
    | wait c a k s => cases hres
    | step hr _ ih => simp [Tree.play, hr, ih hres]
  · intro h
    induction t generalizing s ops rs with
    | ret m => cases h; exact .ret _ _
    | op c a k ih => cases h; exact .step rfl (ih _ _ _ _ rfl)

end Hydropus.IO
