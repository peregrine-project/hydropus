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

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

-- the theorem applies to a block of functions by structural recursion: with `checked` its premises are computed, and there is no warning
/-- info: 1 -/
#guard_msgs in #hydropus run (if isEven 10 then 1 else 0) with { translator := .builtin, checked := true }

/-! A program to which the theorem does not apply, with a quotient: the message says so, whether it is run or written to a file. -/

def ofQuot : Nat := Quot.lift (r := fun _ _ : Nat => False) (fun n => n) (fun _ _ h => h.elim) (Quot.mk _ 5)

/--
info: 5
---
warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers
-/
#guard_msgs (ordering := sorted) in #hydropus run ofQuot with { translator := .builtin }

/-- warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers -/
#guard_msgs (warning, drop info) in #hydropus mlir ofQuot

/-- warning: the correctness theorem does not apply to this program: frontChecksCB: the fragment of terms that the proof of erasure covers -/
#guard_msgs (warning, drop info) in #hydropus llvm ofQuot with { translator := .builtin }

-- `validate` tries the theorem of the option `guarantee` too. It applies to this program, whose module has the same text, and `checked` decides as `validate`
/-- info: The correctness theorem applies (Hydropus.class_correct: a number). -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate ofQuot with { translator := .builtin, checked := true }
/-- info: 5 -/
#guard_msgs in #hydropus run ofQuot with { translator := .builtin, checked := true }

/-- No theorem speaks about a `partial` function. -/
partial def steps (n : Nat) : Nat := if n = 0 then 0 else steps (n - 1) + 1

/-- error: Hydropus refuses the program. the correctness theorem does not apply (option `checked`): -/
#guard_msgs (substring := true) in #hydropus run (steps 4) with { translator := .builtin, checked := true }

/-- error: `optimise` is not a field of structure `Hydropus.Config` -/
#guard_msgs (substring := true) in #hydropus eval third with { optimise := false }

/--
info: 30
---
warning: the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run thirdD with { translator := .builtin, front := .compiler }

-- `getD` mentions the panic of `xs[i]!`, which is `default`; without the option the message of the panic is a string of the program
/-- info: 30 -/
#guard_msgs (info, drop warning) in #hydropus run thirdD with { translator := .builtin }

#guard thirdD == 30

/--
info: 30
---
warning: it was not computed whether the correctness theorem for programs with arrays, byte arrays and strings applies to this program (`#hydropus validate`, or the option `checked`)
-/
#guard_msgs (ordering := sorted) in #hydropus run thirdD with { panicAsDefault := false }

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
info: The correctness theorem applies (Hydropus.kernel_correct: value).
holds  prepCheckD
holds  frontEndB
holds  frontChecksCB
holds  compileK4E 3 gives a program
holds  textT gives a text: the part of the module that a run can reach
-/
#guard_msgs (substring := true) in #hydropus validate third -- the next line is about the value, and depends on the time: the proof takes nearly the 60 s of its limit

/--
The bounds on sizes, with the numbers of the program:
  nested binders in a definition of 32768 nodes or more (the largest definition has 36 nodes): 0, the bound is 65535
  constructors of a type: 2, the bound is 250
  parameters and fields of a constructor: 3, the bound is 255
  branches of a match: 2, the bound is 250
  the number of a constructor that the program builds: 1, the bound is 244
  parameters of a function of which a closure is made: 1, the bound is 8189
  calls and constructors in the program: 43, the bound is 499999999999
  the number of a field that the program reads, from 0: 1, the bound is 268435454
  fields of a constructor that the program builds: 3, the bound is 255
  a literal of the λpure program: 40, the bound is 9223372036854775807
Conclusion (Route.CorrectPart): the program returns its number, of any size, or an operation of the model fails. It assumes the contract of those of the two allocators and the seven kernels that the module names.
-/
#guard_msgs (substring := true) in #hydropus validate third

/-- A literal above the fuel of the older check of the environment, which refused it. -/
def big : Nat := 1000003 + 1

/-- info: The correctness theorem applies (Hydropus.kernel_correct: value). -/
#guard_msgs (substring := true) in #hydropus validate big

/-- info: 1000004 -/
#guard_msgs in #hydropus run big with { translator := .builtin, checked := true }

/-! The front `.compiler`: programs to which its theorem applies, and one with a function that Lean implements in C. -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

/--
info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term).
holds  lcnfPure gives a program
holds  textT gives a text: the part of the module that a run can reach
holds  natDeclB
holds  wcheck
holds  adeqGen
holds  certB
holds  SrcEval, IsNatVal: the program has the value 10
The theorem uses the axiom Cardinal.exists_inaccessibles.
The theorems of the program: Lean's kernel accepts their proofs, the definitions, the inductive types and the main term.
The bounds on sizes, with the numbers of the program:
  the number of a constructor that the program builds: 1, the bound is 244
  parameters of a function of which a closure is made: 0, the bound is 8189
  calls and constructors in the program: 9, the bound is 499999999999
  the number of a field that the program reads, from 0: 0, the bound is 268435454
  fields of a constructor that the program builds: 0, the bound is 255
  a literal of the λpure program: 5, the bound is 9223372036854775807
Conclusion (Route.CorrectPart): the program returns its number, of any size, or an operation of the model fails. It assumes the contract of those of the two allocators and the seven kernels that the module names.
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

/-- A value above 63 bits. The module computes it with its own functions for large numbers. -/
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

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term). -/
#guard_msgs (substring := true) in #hydropus validate (pick true) with { front := .compiler }

/-- info: 1 -/
#guard_msgs in #hydropus run (pick true) with { translator := .builtin, front := .compiler, checked := true }

def letter : Nat := 'a'.toNat

-- a character: `compile_correct_compiler` does not cover the code, and the theorem for arrays, strings and words does
/-- info: The correctness theorem for programs with arrays applies (Hydropus.compile_correct_arrays). -/
#guard_msgs (substring := true) in #hydropus validate letter with { front := .compiler }

def million : Nat := 1000000

/-- holds  certB -/
#guard_msgs (substring := true) in #hydropus validate million with { front := .compiler }

/-- info: List.cons 3 List.nil -/
#guard_msgs (info, drop warning) in #hydropus run sort [3]
