import Hydropus.Backend

/-!
# Test: the option `result` against the value of a λpure file

Run from `proof/Middle` after `lake build Hydropus.Backend`: `lake env lean ../../tests/usage/LPureRefuse.lean`. With `result := .unary` a file whose entry gives an
object of another kind is refused before the code generator, by each action that makes code and by `validate`: the reader of numbers in unary has no meaning at
such a value. `Cli.lean` has the same cases for the tool.
-/

open Lean Hydropus

def dir : String := "../../tests/usage/lpure/"

/-- The message of a refusal has the text `s`. -/
def refuses (file : String) (r : PureResult) (act : Action) (s : String) (c : Config := {}) : CoreM Unit := do
  let a ← answer { c with result := r } (.file (dir ++ file)) act
  match a.error? with
  | none => throwError "{file} is not refused: {(a.out.take 200).toString}"
  | some (m, _) => unless (m.splitOn s).length > 1 do throwError "{file}: another message: {m}"

def accepts (file : String) (r : PureResult) (act : Action) (c : Config := {}) : CoreM Unit := do
  if let some (m, _) := (← answer { c with result := r } (.file (dir ++ file)) act).error? then throwError "{file} is refused: {m}"

/-- The compiled program prints `v`. -/
def gives (file v : String) (c : Config := {}) : CoreM Unit := do
  let a ← answer c (.file (dir ++ file)) .run
  if let some (m, _) := a.error? then throwError "{file}: {m}"
  unless a.out == v do throwError "{file}: the output is {a.out} and not {v}"

run_meta do
  for act in [Action.validate, .mlir none] do
    refuses "OddEven.sexp" .unary act "the result is not a number in unary"
    accepts "Nat.sexp" .unary act
  -- without the option there is code, but the driver cannot print the result: `run` and `validate` refuse the program (`Accept.lean` compares them)
  accepts "OddEven.sexp" .value (.mlir none)
  for act in [Action.validate, .run] do refuses "OddEven.sexp" .value act "the result is not a number"
  -- a function whose name LLVM reads as one of its own: the refusal says what to rename. In the LLVM IR the function has the prefix `hyd.`, so only `mlir` refuses
  -- the program, and `validate` says so. The optimiser puts this function in the place of its call
  refuses "Llvm.sexp" .value (.mlir none) "rename `llvm.foo`" { optimize := false }
  for act in [Action.validate, .run, .llvm none] do accepts "Llvm.sexp" .value act { optimize := false }
  unless ((← answer { optimize := false } (.file (dir ++ "Llvm.sexp")) .validate).out.splitOn "rename `llvm.foo`").length > 1 do throwError "validate has no line about `mlir`"
  accepts "Llvm.sexp" .value (.mlir none)
  -- the pass `kernels` needs a name that the program has: `validate` says which. The program compiles, by the function in C
  refuses "Blocked.sexp" .value .validate "rename `hyd.kern.subShift`"
  gives "Blocked.sexp" "196"

-- functions with the names of functions of C, also without the optimiser, which would put them in the place of their calls
run_meta do
  for c in [({} : Config), { optimize := false }, { optimize := false, numbers := .small }] do gives "Names.sexp" "78" c
