import Hydropus.Command

/-!
# Test: the option `joinCall` changes the text

Run from `proof/Middle` after `lake build Hydropus.Command`: `lake env lean ../../tests/usage/JoinCall.lean`.

Three branches of `row` go on with the same code, which calls `row` and then makes a cell. With `joinCall` the text has one call of the function to itself, and without it three, by both
fronts, also in a program with an array. The values are the same. The test calls the function behind the command, so it fails if the option does not come to the passes.
-/

open Lean Elab Command Meta

namespace JoinCallTest

/-- A row of the table for the longest common subsequence. -/
def row (x d : Nat) : List Nat → List Nat → Nat → List Nat
  | y :: ys, u :: us, l =>
    let v := if x = y then d + 1 else max l u
    v :: row x u ys us v
  | _, _, _ => []

def lcs (xs ys : List Nat) : Nat := (xs.foldl (fun r x => row x 0 ys r 0) (ys.map fun _ => 0)).foldl (fun _ a => a) 0

def small : Nat := lcs [1, 2, 3, 4, 5, 6, 7] [2, 9, 4, 5, 8, 7]

/-- The same with the first sequence in an array: the passes get a set of functions that stay. -/
def smallArray : Nat :=
  let ys := [2, 9, 4, 5, 8, 7]
  ((#[1, 2, 3, 4, 5, 6, 7] : Array Nat).foldl (fun r x => row x 0 ys r 0) (ys.map fun _ => 0)).foldl (fun _ a => a) 0

/-- For each function of the text that calls itself: the number of these calls. -/
def selfCalls (text : String) : List Nat :=
  let sym (before l : String) : Option String := match l.splitOn before with
    | _ :: s :: _ => (s.splitOn "\"").head?
    | _ => none
  let (ns, _) := (text.splitOn "\n").foldl (init := (([] : List Nat), "")) fun (ns, cur) l =>
    if let some f := sym "sym_name = \"" l then (0 :: ns, f)
    else if sym "callee = @\"" l == some cur then ((ns.headD 0 + 1) :: ns.tail, cur) else (ns, cur)
  ns.filter (0 < ·)

def answer (f : Name) (c : Hydropus.Config) (act : Hydropus.Action) : CommandElabM String := liftTermElabM <| withoutModifyingEnv do
  let b ← Hydropus.backend
  let a ← b c (← Hydropus.inputOf c (mkConst f)) act
  if let some (m, _) := a.error? then throwError m
  return a.out

def test (f : Name) : CommandElabM Unit := do
  for front in [Hydropus.Front.kernel, .compiler] do
    let on ← answer f { front, joinCall := true } (.mlir none)
    let off ← answer f { front, joinCall := false } (.mlir none)
    let (n, m) := ((selfCalls on).sum, (selfCalls off).sum)
    logInfo m!"{f}, {repr front}: self calls with joinCall: {selfCalls on}, without: {selfCalls off}"
    unless n + 2 == m do logError m!"two calls less are expected"
    for joinCall in [true, false] do
      let v ← answer f { front, joinCall, translator := .builtin } .run
      unless v.trimAscii.toString == "4" do logError m!"the value is {v} and not 4"

run_cmd test ``small
run_cmd test ``smallArray

-- `smallArray` goes the way of programs with arrays, with the same list of passes
/-- info: The correctness theorem for programs with arrays applies (Hydropus.compile_correct_arrays) -/
#guard_msgs (info, drop warning, substring := true) in #hydropus validate smallArray with { front := .compiler }

end JoinCallTest
