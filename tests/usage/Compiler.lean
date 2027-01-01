import Hydropus.Command

/-!
# For which source the theorem of the front `.compiler` covers a program

From `proof/Middle`: `lb env lean ../../tests/usage/Compiler.lean`. The theorem is `Hydropus.compiler_correct`. For each source two programs, and programs without one with the
message of `validate`. Large literals have their own file (`Literals.lean`).
-/

/-! ## The theorems of the program as axioms -/

/-- Recursion on a measure in `Nat`. -/
def halves (n : Nat) : Nat := if h : n = 0 then 0 else halves (n / 2) + 1
termination_by n
decreasing_by omega

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with theorems as axioms) -/
#guard_msgs (substring := true) in #hydropus validate (halves 100) with { front := .compiler }

/-- info: 7 -/
#guard_msgs in #hydropus run (halves 100) with { translator := .builtin, front := .compiler, checked := true }

def sumTo (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + i
  return s

-- the loop of the library passes a proof with a cast along an equation to its next step. The semantics evaluates each argument and has no rule for a cast, so the proof is a theorem of its own
/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with theorems as axioms) -/
#guard_msgs (substring := true) in #hydropus validate (sumTo 10) with { front := .compiler }
/-- Proofs in the functions of the program that are theorems of their own in the program of the theorem: -/
#guard_msgs (substring := true) in #hydropus validate (sumTo 10) with { front := .compiler }

/-- A range with a step, and a loop that ends early. -/
def firsts (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [1:n:2] do
    if i * i > 10 then return s
    s := s + i
  return s

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with theorems as axioms) -/
#guard_msgs (substring := true) in #hydropus validate (firsts 6) with { front := .compiler }

/-- info: 4 -/
#guard_msgs (info, drop warning) in #hydropus run (firsts 6) with { translator := .builtin, front := .compiler }

/-- The loop over a list passes a proof with a match on `∃` to its next step. -/
def sumOf (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + x
  return s

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term -/
#guard_msgs (substring := true) in #hydropus validate (sumOf [1, 2, 3]) with { front := .compiler }

/-- A match on literals has a cast in the data, and there the semantics has no rule. -/
def named (n : Nat) : Nat := match n with
  | 5 => 7
  | 100 => 1
  | _ => n

/-- SrcEval: the program has no value in the semantics of the theorem: a cast along an equation (`Eq.rec`) -/
#guard_msgs (substring := true) in #hydropus validate (named 5) with { front := .compiler }

/-- info: 45 -/
#guard_msgs (info, drop warning) in #hydropus run (sumTo 10) with { translator := .builtin, front := .compiler }

-- `validate` names the axioms
/-- In the program of the theorem these are assumed by their statement, since the typed environment has no proof of them -/
#guard_msgs (substring := true) in #hydropus validate (halves 100) with { front := .compiler }

/-! ## Functions that Lean's compiler replaces -/

def mapped (n : Nat) : Nat := ([1, 2, 3].map (· + n)).foldl (· + ·) 0

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate (mapped 10) with { front := .compiler }

def kept (n : Nat) : Nat := ([1, 2, 3, 4].filter (· < n)).foldl (· + ·) 0

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate (kept 3) with { front := .compiler }

-- a replaced function whose loop is private (`Nat.repeatTR.loop`), and a literal above the limit of the eraser
def iterated : Nat := Nat.repeat (fun x => (x * x + 1) % 1000000007) 6 3

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with replacements) -/
#guard_msgs (substring := true) in #hydropus validate iterated with { front := .compiler }

/-! ## A function with the name of an operation of the semantics (`Nat.blt`), of which Lean compiles the code -/

def below (n : Nat) : Nat := if Nat.blt n 10 then n else 10

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in #hydropus validate (below 7) with { front := .compiler }

/-! ## A monadic helper without λs of its own -/

def tickTwice : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  modify (· * 2)
  return n

def ticks (n : Nat) : Nat := let (a, s) := (do let x ← tickTwice; let y ← tickTwice; return x + y : StateM Nat Nat).run n; a * 1000 + s

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in #hydropus validate (ticks 5) with { front := .compiler }

/-! ## No theorem -/

/-- A recursion that is not on a measure in `Nat` has no value in the semantics: the theorem would say nothing, so `validate` refuses it. -/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

/-- The correctness theorem does not apply. -/
#guard_msgs (substring := true) in #hydropus validate (ack 1 2) with { front := .compiler }

/-! ## Arrays: `Hydropus.compile_correct_arrays` -/

def viaArray : Nat := (#[1, 2, 3].push 4).size

/-- info: The correctness theorem for programs with arrays applies (Hydropus.compile_correct_arrays). -/
#guard_msgs (substring := true) in #hydropus validate viaArray with { front := .compiler }
