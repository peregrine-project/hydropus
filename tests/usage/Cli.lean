import Lean

/-!
# Test of the shell tool

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/Cli.lean`. It calls the tool on `Sort.lean` and
compares the exit code and the output. No part needs `mlir-translate`.
-/

def tool : String := ".lake/build/bin/hydropus"
def dir : String := "../../tests/usage/"

/-- One call: the arguments, the exit code, a text in the output or the messages. -/
structure Case where
  args : List String
  code : UInt32
  has : String

def ll : List String := ["--llvm-printer", "builtin"]

def cases (tmp : String) : List (List Case) := [
  -- the default is the printer of Hydropus, `ll`
  [⟨["run", dir ++ "Sort.lean", "--entry", "third"], 0, "30"⟩],
  [⟨["exe", dir ++ "Sort.lean", "--entry", "third", "-o", tmp ++ "/third"] ++ ll, 0, ""⟩],
  [⟨["mlir", dir ++ "Sort.lean", "--entry", "third", "-o", tmp ++ "/third.mlir", "-v"], 0, "mlir_bytes"⟩],
  [⟨["llvm", dir ++ "Sort.lean", "--entry", "third"] ++ ll, 0, "passB.main"⟩],
  -- the warnings about the theorem: its checks were not all run, or one is false
  [⟨["exe", dir ++ "Sort.lean", "--entry", "third", "-o", tmp ++ "/warned"] ++ ll, 0, "`prepCheckD`) was not run (`#hydropus validate`"⟩,
   ⟨["mlir", dir ++ "Features.lean", "--entry", "Features.quotients", "-o", tmp ++ "/quot.mlir"], 0, "does not apply to this program: frontChecksCB"⟩],
  [⟨["erase", dir ++ "Sort.lean", "--entry", "third", "-o", tmp ++ "/third.ast"], 0, ""⟩,
   -- the file defines `Nat.ble`, which the route from λ□ takes for an operation of the run-time system
   ⟨["run", tmp ++ "/third.ast"] ++ ll, 1, "axNoBodyB"⟩,
   ⟨["eval", tmp ++ "/third.ast"], 0, "30"⟩],
  -- programs of Rocq, erased by Peregrine's plugin
  [⟨["run", dir ++ "MutEven.ast"] ++ ll, 1, "not a number: "⟩, ⟨["eval", dir ++ "MutEven.ast"], 0, ""⟩,
   ⟨["validate", dir ++ "MutEven.ast"], 1, "says nothing about this program"⟩,
   ⟨["run", dir ++ "MutEven.ast", "--result", "bool", "-v"] ++ ll, 0, "lbox_route=counts"⟩,
   ⟨["validate", dir ++ "MutEven.ast", "--result", "bool"], 0, "Hydropus.file_correct"⟩],
  [⟨["run", dir ++ "NestSum.ast", "-v"] ++ ll, 0, "lbox_route=counts"⟩, ⟨["eval", dir ++ "NestSum.ast"], 0, ""⟩,
   ⟨["validate", dir ++ "NestSum.ast"], 0, "Hydropus.file_correct"⟩],
  -- λpure files of Peregrine (`LPureTest.lean` has their values)
  [⟨["run", dir ++ "lpure/Nat.sexp", "--result", "unary"] ++ ll, 0, "3"⟩,
   ⟨["run", dir ++ "lpure/Closure.sexp", "--result", "unary"] ++ ll, 0, "5"⟩,
   ⟨["run", dir ++ "lpure/CaseId.sexp", "--result", "unary"] ++ ll, 0, "1"⟩],
  [⟨["run", dir ++ "lpure/IntPrim2.sexp"] ++ ll, 0, "2286"⟩, ⟨["run", dir ++ "lpure/BoolNat.sexp"] ++ ll, 0, "7"⟩,
   ⟨["run", dir ++ "lpure/Fun.sexp", "--result", "12"] ++ ll, 0, "145"⟩],
  [⟨["eval", dir ++ "lpure/IntPrim2.sexp"], 0, "2286"⟩, ⟨["eval", dir ++ "lpure/Nat.sexp"], 4, "not a number"⟩,
   ⟨["ast", "pure", dir ++ "lpure/Nat.sexp"], 0, "passB.main"⟩, ⟨["ast", "box", dir ++ "lpure/Nat.sexp"], 2, "no way back"⟩,
   ⟨["validate", dir ++ "lpure/IntPrim2.sexp"], 0, "Hydropus.file_correct"⟩,
   ⟨["run", dir ++ "lpure/Nat.sexp", "--result", "x"], 2, "--result x"⟩],
  [⟨["eval", dir ++ "Sort.lean", "--entry", "third"], 0, "30"⟩],
  [⟨["ast", "box", dir ++ "Sort.lean", "--entry", "third"], 0, "Untyped"⟩],
  [⟨["ast", "pure", dir ++ "Sort.lean", "--entry", "third"], 0, "passB.main"⟩],
  [⟨["validate", dir ++ "Sort.lean", "--entry", "third"], 0, "Hydropus.kernel_correct: value"⟩,
   ⟨["run", dir ++ "Sort.lean", "--entry", "third", "--checked", "--env-fuel", "5000", "-v"] ++ ll, 0, "premises=hold"⟩],
  [⟨["run", dir ++ "Sort.lean", "--entry", "thirdD"] ++ ll, 0, "30"⟩,
   ⟨["run", dir ++ "Sort.lean", "--entry", "thirdD", "--config", "{ panicAsDefault := false }"], 0, "30"⟩],
  -- a result that is no number: a constructor `true`, and a unary number that is not asked for
  [⟨["run", dir ++ "lpure/OddEven.sexp"] ++ ll, 1, "not a number"⟩, ⟨["validate", dir ++ "lpure/OddEven.sexp"], 1, "not a number"⟩, ⟨["run", dir ++ "lpure/OddEven.sexp", "--result", "unary"] ++ ll, 1, "not a number in unary"⟩,
   ⟨["run", dir ++ "lpure/Nat.sexp"] ++ ll, 1, "in unary"⟩],
  [⟨["run", dir ++ "Sort.lean", "--entry", "thirdD", "--front", "compiler"] ++ ll, 0, "30"⟩],
  [⟨["run", dir ++ "Sort.lean", "--entry", "third", "--config", "{ optimize := false, translator := .builtin }"], 0, "30"⟩],
  [⟨["run", dir ++ "Sort.lean", "--entry", "sort"], 1, "import Hydropus.Entry.Val"⟩, ⟨["run", dir ++ "Sort.lean"], 1, "no definition `main`"⟩],
  -- a module that Lake has built, and the λ□ program beside the result
  [⟨["eval", "LeanToLambdaBox.Erasure.Pure", "--entry", "Erasure.macroInlineFuel"], 0, "65536"⟩,
   ⟨["eval", "No.Such.Module"], 2, "lake build No.Such.Module"⟩],
  [⟨["eval", dir ++ "Sort.lean", "--entry", "third", "--keep-ast", tmp ++ "/keep.ast"], 0, "30"⟩,
   ⟨["eval", tmp ++ "/keep.ast"], 0, "30"⟩],
  [⟨["run", dir ++ "Sort.lean", "--entry", "third", "--config", "{ optimise := false }"], 2, "optimise"⟩],
  -- the list of passes, a pass that is left out, and a name that is no pass
  [⟨["--passes"], 0, "specialise"⟩, ⟨["run", dir ++ "Sort.lean", "--entry", "third", "--without", "specialise", "--without", "sink"] ++ ll, 0, "30"⟩,
   ⟨["run", dir ++ "Sort.lean", "--entry", "third", "--without", "nonsense"], 2, "there is no pass `nonsense`"⟩],
  -- the passes on λ□ have names as the others
  [⟨["--passes"], 0, "oneField"⟩, ⟨["run", dir ++ "Sort.lean", "--entry", "third", "-v"] ++ ll, 0, "oneField"⟩,
   ⟨["run", dir ++ "Sort.lean", "--entry", "third", "--without", "oneField"] ++ ll, 0, "30"⟩],
  [⟨["run", "p.v"], 2, "peregrine erase"⟩, ⟨["frob", "p.ast"], 2, "unknown command"⟩, ⟨["--help"], 0, "Exit codes"⟩]]

def check (c : Case) : IO (Bool × String) := do
  let t ← IO.monoMsNow
  let o ← IO.Process.output { cmd := tool, args := c.args.toArray }
  let all := o.stdout ++ o.stderr
  let good := o.exitCode == c.code && (c.has.isEmpty || (all.splitOn c.has).length > 1)
  let line := s!"{if good then "ok  " else "FAIL"} {(← IO.monoMsNow) - t} ms  {" ".intercalate c.args}"
  return (good, if good then (if all.length < 40 then s!"{line}  =>  {all.trimAscii}" else line) else s!"{line}\n  exit code {o.exitCode}: {all.take 600}")

/-- The groups run five at a time, so that another test can run beside this one; the cases of a group run in order. -/
def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let mut bad := 0
  let mut rest := cases tmp.toString
  while !rest.isEmpty do
    let jobs ← (rest.take 5).mapM fun g => IO.asTask (prio := .dedicated) (g.mapM check)
    rest := rest.drop 5
    for j in jobs do
      for (good, l) in ← IO.ofExcept j.get do
        IO.println l
        unless good do bad := bad + 1
  let exe := tmp / "third"
  let o ← IO.Process.output { cmd := exe.toString }
  IO.println s!"the executable prints {o.stdout.trimAscii}"
  unless bad == 0 && o.stdout.trimAscii.toString == "30" do throw <| IO.userError s!"{bad} cases fail"

#eval main
