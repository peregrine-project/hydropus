import Hydropus.Command

/-!
# Test of the command `#hydropus` in a Lean file

Run from `proof/Middle` after `lake build HydropusCommand`: `lake env lean ../../tests/usage/InFile.lean`. The expected messages are
written before each command.
-/

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

def third : Nat := nth (sort [30, 10, 40, 20]) 2
def thirdD : Nat := (sort [30, 10, 40, 20]).getD 2 0

/--
info: 30
---
warning: it was not computed whether the correctness theorem applies to this program: the check of the typed environment (`prepCheckD`) was not run (`#hydropus validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run third with { translator := .builtin }

-- in the tests below that warning is left out
/-- info: 3 -/
#guard_msgs (info, drop warning) in #hydropus nth (insert 3 [2]) 1 with { translator := .builtin }

/-- info: 1267650600228229401496703205377 -/
#guard_msgs (info, drop warning) in #hydropus run (2 ^ 100 + 1) with { translator := .builtin }

/-- info: 30 -/
#guard_msgs in #hydropus eval third

/-- info: 30 -/
#guard_msgs (info, drop warning) in #hydropus run third with { translator := .builtin, optimize := false }

/-! A program to which the theorem does not apply: the message says so, whether it is run or written to a file. -/

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

/--
info: 1
---
warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers
-/
#guard_msgs (ordering := sorted) in #hydropus run (if isEven 10 then 1 else 0) with { translator := .builtin }

/-- warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers -/
#guard_msgs (warning, drop info) in #hydropus mlir (if isEven 10 then 1 else 0)

/-- warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers -/
#guard_msgs (warning, drop info) in #hydropus llvm (if isEven 10 then 1 else 0) with { translator := .builtin }

/-- error: Hydropus refuses the program. the correctness theorem does not apply (option `checked`): -/
#guard_msgs (substring := true) in #hydropus run (if isEven 10 then 1 else 0) with { translator := .builtin, checked := true }

/-- error: `optimise` is not a field of structure `Hydropus.Config` -/
#guard_msgs (substring := true) in #hydropus eval third with { optimise := false }

/--
info: 30
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run thirdD with { translator := .builtin, front := .compiler }

-- `getD` mentions the panic of `xs[i]!`, which is `default`; without the option the message of the panic is refused
/-- info: 30 -/
#guard_msgs (info, drop warning) in #hydropus run thirdD with { translator := .builtin }

/-- error: Hydropus refuses the program. front: outside the fragment: string literal, in `thirdD` → `List.getD` -/
#guard_msgs (substring := true) in #hydropus run thirdD with { panicAsDefault := false }

/-- A panic that is reached: the value is `default`, as in Lean. -/
def wrongIndex : Nat := [3, 4][7]! + 1

/-- info: 1 -/
#guard_msgs (info, drop warning) in #hydropus run wrongIndex with { translator := .builtin }

/-- A panic of the user's, in a recursive function and behind a definition. -/
def fail (_n : Nat) : Nat := panic! "no such number"
def down : Nat → Nat
  | 0 => 5
  | 1 => fail 1
  | n + 2 => down n + 1

/-- info: 7 -/
#guard_msgs (info, drop warning) in #hydropus run (down 4 + down 3 - 1) with { translator := .builtin }

/--
info: The correctness theorem applies (Hydropus.compile_correct, from Middle.Inline.Hyd.Prep.prep_value).
holds  prepCheckD
holds  frontEndB
holds  frontChecksCB
holds  compileK4E 3 gives a program
holds  Route.text gives a text
not computed  BudgetR: the run handles fewer than 2^32 references, counted over the whole run
not computed  LeanMN.Eval: the program has a value, a number
-/
#guard_msgs in #hydropus validate third

/-- A literal above the fuel of the older check of the environment, which refused it. -/
def big : Nat := 1000003 + 1

/-- info: The correctness theorem applies (Hydropus.compile_correct -/
#guard_msgs (substring := true) in #hydropus validate big

/-- info: 1000004 -/
#guard_msgs in #hydropus run big with { translator := .builtin, checked := true }

/-! The front `.compiler`: a program to which its theorem applies, and one that the check `klSimE` does not relate to its kernel term. -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

/--
info: The correctness theorem applies (Hydropus.compile_correct_compiler, from Middle.Inline.Hyd.lcnfVeirHyd_mode).
holds  lcnfPure gives a program
holds  Route.text gives a text
holds  natDeclB
holds  wcheck
holds  adeqGen
holds  klSimE
not computed  BudgetR: the run handles fewer than 2^32 references, counted over the whole run
not computed  SrcEval, IsNatVal: the program has a value, a number
The theorem leaves open that the program overflows 63 bits (Overflow63N). It uses the axiom Cardinal.exists_inaccessibles.
-/
#guard_msgs in #hydropus validate (double 5) with { front := .compiler }

/-- info: 10 -/
#guard_msgs in #hydropus run (double 5) with { translator := .builtin, front := .compiler, checked := true }

/--
info: 10
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run (double 5) with { translator := .builtin, front := .compiler }

/-- A value above 63 bits. The theorem of the front `.compiler` says nothing about this program; the run-time system computes it with
large numbers. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

#guard pow2 70 == 1180591620717411303424

/--
info: 1180591620717411303424
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run (pow2 70) with { translator := .builtin, front := .compiler }

def pick (b : Bool) : Nat := match b with | true => 1 | false => 2

/-- error: The correctness theorem does not apply. -/
#guard_msgs (substring := true) in #hydropus validate (pick true) with { front := .compiler }

/-- error: Hydropus refuses the program. the correctness theorem does not apply (option `checked`): chk -/
#guard_msgs (substring := true) in #hydropus run (pick true) with { translator := .builtin, front := .compiler, checked := true }

/--
error: Hydropus compiles a value of type `Nat`, and this term has the type
  List Nat
Compile a function of it to `Nat`.
-/
#guard_msgs in #hydropus run sort [3]
