import Hydropus.Backend

/-!
# Test: `validate` refuses what `run` refuses, with the same text, on every route

Run from `proof/Middle` after `lake build Hydropus.Backend`: `lake env lean ../../tests/usage/Accept.lean`. One function, `acceptCode` of `Hydropus/Accept.lean`, decides for
all commands. Each line here is a program with options: `exe` refuses it before a file is written, and the text of the refusal is in the message of `validate`.
-/

open Lean Hydropus

namespace AcceptTest

def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + n
def plain : Nat := sum 10
def push : Nat := (#[1, 2, 3].push 4).size
def text : Nat := ("ab" ++ "c").length

/-- A nested type. -/
inductive Rose where
  | node : Nat → List Rose → Rose
def rose : Nat := match Rose.node 7 (.cons (.node 8 .nil) .nil) with
  | .node n _ => n

def double (n : Nat) : Nat := sum n + n

def has (s w : String) : Bool := (s.splitOn w).length > 1

/-- The program is refused by `exe` with a text that has `w`; `validate` has the whole text, and the same exit code. With `code` also `mlir` and `llvm` give it. -/
def both (what : String) (c : Config) (i : Input) (w : String) (code : Bool := false) : CoreM Unit := do
  let some (e, n) := (← answer c i (.exe "/nonexistent/prog")).error? | throwError "{what}: `exe` does not refuse the program"
  let some (v, k) := (← answer c i .validate).error? | throwError "{what}: `validate` does not refuse the program, and `exe` says: {e}"
  unless has e w do throwError "{what}: another reason: {e}"
  unless has v e do throwError "{what}: `exe` says: {e}\n`validate` says: {v}"
  unless n == k do throwError "{what}: the exit codes are {n} and {k}"
  if code then for act in [Action.mlir none, .llvm none] do
    unless (← answer c i act).error? == some (e, n) do throwError "{what}: another answer of `mlir` or `llvm`"
  logInfo m!"{what}: {e}"

def t (n : Name) : Input := .term (mkConst n)
def f (s : String) : Input := .file ("../../tests/usage/" ++ s)
/-- Another object file with the kernels, for a module that calls none, and one that is not there. -/
def smallK : Config := { numbers := .small, kernels := some "none.o" }
def noFile : Config := { kernels := some "/nonexistent/none.o" }

-- files: the result is no number, and the compiler cannot tell
run_meta do
  both "λpure, a constructor" {} (f "lpure/OddEven.sexp") "the result is not a number"
  both "λpure, a number in unary" {} (f "lpure/Nat.sexp") "in unary"
  both "λpure, the compiler cannot tell" {} (f "lpure/Mixed.sexp") "the compiler cannot tell whether the result is a number"
  both "λ□, a constructor" {} (f "MutEven.ast") "the result is not a number"
  both "λpure, kernels" noFile (f "lpure/IntPrim2.sexp") "is not found"
  both "λpure, kernels and the small module" smallK (f "lpure/BoolNat.sexp") "option `kernels`"
  both "λ□, kernels" noFile (f "NestSum.ast") "is not found"

-- no route gives a name that the text format does not take, so `PrintTest.lean` has that refusal for modules that are made by hand

-- Lean terms, with both fronts
run_meta do
  both "the front of the kernel, kernels and the small module" smallK (t ``plain) "option `kernels`"
  both "the front of the kernel, kernels" noFile (t ``plain) "is not found"
run_meta do
  both "the front of the compiler, kernels and the small module" { smallK with front := .compiler } (t ``plain) "option `kernels`"
  both "the front of the compiler, kernels" { noFile with front := .compiler } (t ``plain) "is not found"
run_meta do
  both "a nested type, kernels" noFile (t ``rose) "is not found"
  both "a nested type, kernels and the small module" smallK (t ``rose) "option `kernels`"

-- arrays and strings
run_meta do
  both "arrays, the small module" { numbers := .small } (t ``push) "option `numbers`" true
  both "arrays, kernels" noFile (t ``push) "is not found"
  both "arrays, the front of the compiler, kernels" { noFile with front := .compiler } (t ``push) "is not found"

-- the stronger theorem
run_meta do
  both "guarantee, kernels" { noFile with guarantee := true } (t ``plain) "is not found"
  both "guarantee, the front of the compiler" { guarantee := true, front := .compiler } (t ``plain) "option `guarantee`" true
  both "guarantee, a nested type" { noFile with guarantee := true } (t ``rose) "is not found"

-- the drivers
run_meta do
  both "a function, the small module" { io := .function, numbers := .small } (t ``double) "the driver needs the module with its own number functions" true
  both "a function, kernels" { noFile with io := .function } (t ``double) "is not found"

-- the verified printer and the one of `mlir-translate` get the same decision
run_meta do
  for translator in [Translator.mlir, .builtin] do
    both s!"{repr translator}, kernels" { noFile with translator } (t ``plain) "is not found"
    both s!"{repr translator}, no number" { translator } (f "lpure/OddEven.sexp") "the result is not a number"

/-- **With the option `checked` the other commands decide as `validate`.** `w?` is a part of the refusal, or nothing for a program that is accepted. -/
def checked (what : String) (c : Config) (i : Input) (w? : Option String) : CoreM Unit := do
  let c := { c with checked := true }
  let v := (← answer c i .validate).error?
  -- without the option `checked` the command compiles the programs that are refused here
  if w?.isSome then if let some (e, _) := (← answer { c with checked := false } i (.mlir none)).error? then throwError "{what}: refused without the option: {e}"
  for act in [Action.mlir none, .llvm none, .run] do
    match v, (← answer c i act).error?, w? with
    | none, none, none => pure ()
    | some (v, n), some (e, k), some w =>
      unless has e v && n == k do throwError "{what}: `validate` says: {v}\nand with `checked`: {e}"
      unless has e "the correctness theorem does not apply (option `checked`)" && has e w do throwError "{what}: another reason: {e}"
    | v, e, _ => throwError "{what}: `validate` says {v.map (·.1)}, and with `checked`: {e.map (·.1)}"
  logInfo m!"{what}: {w?.getD "accepted"}"

-- files. A builtin that the model of the theorem does not have is left without the optimiser
run_meta do
  checked "λpure, a builtin without a definition" { optimize := false } (f "lpure/Blocked.sexp") (some "functions without a definition")
  checked "λpure" {} (f "lpure/BoolNat.sexp") none
  checked "λ□" {} (f "NestSum.ast") none
run_meta do
  checked "the front of the kernel" {} (t ``plain) none
  checked "the front of the compiler" { front := .compiler } (t ``plain) none
run_meta do
  checked "a nested type" {} (t ``rose) none
  checked "arrays" {} (t ``push) none

/-! A theorem that applies only to the program of another option: `validate` speaks about the program of `run`, refuses, and names the option. Here the quotient is
outside `kernel_correct`, and `class_correct` is about the program without the replacement of `slow` by `fast`. -/

def slow : List Nat → Nat
  | [] => 0
  | x :: xs => x + slow xs
def go : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => go xs (a + x)
def fast (xs : List Nat) : Nat := go xs 0
theorem go_eq (xs : List Nat) : ∀ a, go xs a = a + slow xs := by
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih => intro a; rw [go, ih, slow, Nat.add_assoc]
@[csimp] theorem slow_fast : @slow = @fast := by
  funext xs; rw [fast, go_eq, Nat.zero_add]
def quot : Nat := Quot.lift (r := fun _ _ : Nat => False) (fun n => n) (fun _ _ h => h.elim) (Quot.mk _ 5) + slow [1, 2, 3]

run_meta do
  let a ← answer {} (t ``quot) .validate
  let some (e, n) := a.error? | throwError "`quot`: `validate` accepts the program of another option"
  let first := "The correctness theorem does not apply to the program that `run` compiles with these options.\n"
  unless e.startsWith (first ++ "With the option `guarantee`") && n == 1 do throwError "`quot`, exit code {n}: {e}"
  checked "another program has the theorem" {} (t ``quot) (some "With the option `guarantee`")
  checked "the option that `validate` names" { guarantee := true } (t ``quot) none
  checked "the same text without the option" { replace := false } (t ``quot) none

-- what `mlir` and `llvm` write for a program without a number, and what `validate` accepts, `exe` accepts
run_meta do
  for act in [Action.mlir none, .llvm none] do
    if let some (m, _) := (← answer {} (f "lpure/Mixed.sexp") act).error? then throwError "no code for `Mixed.sexp`: {m}"
  let a ← answer {} (t ``plain) .validate
  if let some (m, _) := a.error? then throwError "`plain` is refused: {m}"
  let a ← answer {} (t ``plain) .run
  unless a.error?.isNone && a.out == "45" do throwError "`plain` gives {a.out}"

end AcceptTest
