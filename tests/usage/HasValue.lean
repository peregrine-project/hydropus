import Hydropus.Command

/-!
# Programs that run and have no value in the semantics of the theorems

From `proof/Middle`: `lb env lean ../../tests/usage/HasValue.lean`. Where the premise that a program has a value fails, the theorems say nothing about the program.
`validate` follows the rules of the semantics (`Middle.Inline.Hyd.hasValue?`) and then says that the theorem does not apply, and at which construct the run stops.
-/

namespace HasValue

/-! ## Recursion that Lean's kernel does not reduce -/

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

-- with a function that Lean's compiler replaces (`List.map`)
/-- SrcEval: the program has no value in the semantics of the theorem: a call of `HasValue.ack` -/
#guard_msgs (substring := true) in
#hydropus validate (([1, 2].map (· + 1)).foldl (· + ·) 0 + ack 1 2) with { front := .compiler }

/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a call of `HasValue.ack` -/
#guard_msgs (substring := true) in
#hydropus validate (([1, 2].map (· + 1)).foldl (· + ·) 0 + ack 1 2) with { unfold := 0 }

-- the function computes by 1000 unfoldings of its equation, and the typed environment accepts each call of the run
/-- holds  LeanMN.Eval: the program has the value 9 -/
#guard_msgs (substring := true) in #hydropus validate (([1, 2].map (· + 1)).foldl (· + ·) 0 + ack 1 2)

-- the body of `h` has a call of another function that does not reduce; the run of `h 0 2` does not come to it
def h : Nat → Nat → Nat
  | 0, 0 => 7
  | 0, m + 1 => h 0 m
  | n + 1, m => ack (h n (m + 5)) m
termination_by n m => (n, m)

/-- SrcEval: the program has no value in the semantics of the theorem: a call of `HasValue.h` -/
#guard_msgs (substring := true) in #hydropus validate (h 0 2) with { front := .compiler }

/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a call of `HasValue.h` -/
#guard_msgs (substring := true) in #hydropus validate (h 0 2) with { unfold := 0 }

-- the first call has fewer recursive calls than the unfoldings, and the second has more
def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)
partial_fixpoint

/-- holds  LeanMN.Eval: the program has the value 0 -/
#guard_msgs (substring := true) in #hydropus validate (down 1) with { unfold := 5 }

/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a call of `HasValue.down._hydropus_new` -/
#guard_msgs (substring := true) in #hydropus validate (down 1 + down 100) with { unfold := 50 }

/-! ## Recursors

The rule for a recursor whose induction hypotheses are not about the last fields asks for a λ in each case. -/

inductive Tree where
  | leaf
  | node (l : Tree) (n : Nat) (r : Tree)

def step (_ : Tree) (n : Nat) (_ : Tree) (a b : Nat) : Nat := a + n + b

noncomputable def sumStep (t : Tree) : Nat := Tree.rec (motive := fun _ => Nat) 0 step t

noncomputable def sumFun (t : Tree) : Nat := Tree.rec (motive := fun _ => Nat) 0 (fun _ n _ a b => a + n + b) t

/-- holds  LeanMN.Eval: the program has the value 3 -/
#guard_msgs (substring := true) in #hydropus validate (sumStep (.node .leaf 3 .leaf))

/-- holds  LeanMN.Eval: the program has the value 3 -/
#guard_msgs (substring := true) in #hydropus validate (sumFun (.node .leaf 3 .leaf))

/-! ## A match on a proof

Where the type of the proof is a structure, or like one, the match takes projections of the proof, and the program has a value. -/

def f (n : Nat) (h : 0 < n ∧ n < 10) : Nat := match h with
  | ⟨_, _⟩ => n

theorem five : 0 < 5 ∧ 5 < 10 := by decide

/-- tested, not proved  SrcEval, IsNatVal: the program has the value 5 -/
#guard_msgs (substring := true) in #hydropus validate (f 5 five) with { front := .compiler }

/-- tested, not proved  LeanMN.Eval: the program has the value 5 -/
#guard_msgs (substring := true) in #hydropus validate (f 5 five)

-- `Exists` is not like a structure. The match is in a proof that is an argument, and the evaluation reads all arguments
theorem half (n : Nat) (h : ∃ k, n = 2 * k) : ∃ k, n + 2 = 2 * k := h.elim fun k h => ⟨k + 1, by omega⟩

def double (n : Nat) (_ : ∃ k, n = 2 * k) : Nat := n

theorem four : ∃ k, 4 = 2 * k := ⟨2, rfl⟩

/-- holds  SrcEval, IsNatVal: the program has the value 6 -/
#guard_msgs (substring := true) in #hydropus validate (double 6 (half 4 four)) with { front := .compiler }

-- the front `.compiler` makes such a proof a theorem of its own
/-- holds  SrcEval, IsNatVal: the program has the value 6 -/
#guard_msgs (substring := true) in
#hydropus validate (double 6 (match four with | ⟨k, h⟩ => ⟨k + 1, by omega⟩)) with { front := .compiler }

/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a match on a proof of `Exists`, whose constructor has fields -/
#guard_msgs (substring := true) in #hydropus validate (double 6 (match four with | ⟨k, h⟩ => ⟨k + 1, by omega⟩))

/-! ## A cast along an equation -/

def cast (n : Nat) (h : n = 5) (x : Fin n) : Nat := (h ▸ x : Fin 5).val

theorem same (n : Nat) : n = n + 0 := rfl

/-- FAILS  SrcEval: the program has no value in the semantics of the theorem: a cast along an equation (`Eq.rec`) -/
#guard_msgs (substring := true) in #hydropus validate (cast 5 (same 5) 3) with { front := .compiler }

/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a cast along an equation (`Eq.rec`) -/
#guard_msgs (substring := true) in #hydropus validate (cast 5 (same 5) 3)

-- the rule compares the two sides of the equation as terms. In unary arithmetic `2 + 1` is built from constructors, and `3` is a literal
def at3 (a b : Nat) (h₁ : a ≤ b) (h₂ : b ≤ a) : Nat := match b, Nat.le_antisymm h₁ h₂ with
  | _, rfl => a

theorem le3 : 2 + 1 ≤ 3 := by decide
theorem ge3 : 3 ≤ 2 + 1 := by decide

/-- SrcEval: the program has no value in the semantics of the theorem: a cast along a proof of `Eq` -/
#guard_msgs (substring := true) in #hydropus validate (at3 (2 + 1) 3 le3 ge3) with { front := .compiler }

-- here the two sides are the same literal, and the match has another cast, along `Eq.refl`
/-- FAILS  LeanMN.Eval: the program has no value in the semantics of the theorem: a cast along an equation (`Eq.rec`) -/
#guard_msgs (substring := true) in #hydropus validate (at3 (2 + 1) 3 le3 ge3)

end HasValue
