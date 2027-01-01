import Hydropus.Command

/-!
# Proofs in the functions of a program that are theorems in the program of the theorem, for the front `.compiler`

From `proof/Middle`: `lb env lean ../../tests/usage/Carried.lean`. The loop `for x in xs` passes a proof with a match to its next step, and `for i in [a:b]` one with a cast. The semantics
has no value for them, so `validate` tries the program with such proofs as theorems (`withValue`, `Middle/Inline/Hyd/LcnfThms.lean`). This step may take the theorem from no program that
has it without the step.
-/

namespace Carried

def sumOf (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + x
  return s

def loop : Nat := sumOf [1, 2]
/-- are theorems of their own in the program of the theorem: 1. -/
#guard_msgs (substring := true) in #hydropus validate loop with { front := .compiler }

/-! ## A match on a proof that is built in the program

The value of `h` is a constructor, and one of its fields is a function with a cast in its body, which no run enters. A theorem in place of the whole proof has no constructor. -/

def ofPair (h : (∀ m, m = 0 → 0 = m) ∧ True) : Nat := match h with
  | ⟨_, _⟩ => 3

def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => ofPair ⟨fun _ hm => hm ▸ rfl, trivial⟩ + pairs n

def pairsTwice : Nat := pairs 2
/-- holds  SrcEval, IsNatVal: the program has the value 6 -/
#guard_msgs (substring := true) in #hydropus validate pairsTwice with { front := .compiler }

-- with a loop, so that the program has no value without the step
def pairsAndLoop : Nat := pairs 2 + sumOf [1, 2]
/-- holds  SrcEval, IsNatVal: the program has the value 9 -/
#guard_msgs (substring := true) in #hydropus validate pairsAndLoop with { front := .compiler }

/-! ## Nested inductive types

The program is compared with a translation, which has no such theorems, so the step is not used there and the message is about the program as Lean has it. No theorem covers the program:
the compiled body of the loop has a proof where its equation `eq_def` has a theorem, and `eqnsB` does not relate the two. -/

inductive Rose where
  | node : Nat → List Rose → Rose

def Rose.root : Rose → Nat
  | node n _ => n

def roseOrLoop (n : Nat) : Nat := if n = 0 then (Rose.node 7 [.node 8 []]).root else sumOf [n]

def nested : Nat := roseOrLoop 0
/-- FAILS  nested inductive types: eqnsB: the compiled body of `List.forIn'.loop` is not the right side of its equation theorem -/
#guard_msgs (substring := true) in #hydropus validate nested with { front := .compiler }

def noLoop (n : Nat) : Nat := if n = 0 then (Rose.node 7 [.node 8 []]).root else n
def nestedOnly : Nat := noLoop 0
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with nested types) -/
#guard_msgs (substring := true) in #hydropus validate nestedOnly with { front := .compiler }

-- the bounds on sizes, on both fronts
/--
The bounds on sizes, with the numbers of the program:
  the number of a constructor that the program builds:
-/
#guard_msgs (substring := true) in #hydropus validate nestedOnly with { front := .compiler }

/--
The bounds on sizes, with the numbers of the program:
  nested binders in a definition of 32768 nodes or more
-/
#guard_msgs (substring := true) in #hydropus validate nestedOnly

/-! ## A program with a function that Lean's compiler replaces (`List.map`), and a loop

The bodies in the program with the replacement are those of the equations `f.eq_def`, in which Lean has made each proof a theorem, so the step has nothing to do there. -/

def mapInLoop (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for i in xs do s := s + ([1, 2].map (· + i)).foldl (· + ·) 0
  return s

def replaced : Nat := mapInLoop [0, 1]
/-- holds  SrcEval, IsNatVal: the program has the value 8 -/
#guard_msgs (substring := true) in #hydropus validate replaced with { front := .compiler }

/-! ## A large literal in a definition that a recursive function calls

The check of a call reads the definitions that it unfolds. It must not end the process, also where the call is not convertible to the body (`byHalves`) and it unfolds all it can. -/

def big : Nat := 998244353

def viaBig : Nat → Nat
  | 0 => 3
  | n + 1 => (viaBig n * 31 + n) % big

def literal : Nat := viaBig 5
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term -/
#guard_msgs (substring := true) in #hydropus validate literal with { front := .compiler }

def byHalves (n : Nat) : Nat := if n = 0 then 3 else (byHalves (n / 2) * 31 + n) % big
termination_by n

def literalWF : Nat := byHalves 5
/-- 90401 -/
#guard_msgs (substring := true) in #hydropus run literalWF with { front := .compiler }
/-- lcnfPure gives a program -/
#guard_msgs (substring := true) in #hydropus validate literalWF with { front := .compiler }

end Carried
