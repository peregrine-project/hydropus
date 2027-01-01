import Lean

/-!
# Test of the option `--llvm-printer mlir`

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/PrinterTest.lean`. It needs `mlir-translate` (or HYDROPUS_MLIR_TRANSLATE), and says so if it
is missing: then nothing is tested, and the test fails.

With both printers a Lean program and a λpure file run to the same value. The file `lpure/Names.sexp` has functions with the names `main`, `strstr`, `strcpy`, `exit` and `free`. In both texts of
the LLVM IR they have the prefix `hyd.`, and no function has the plain name. The option `-O0` is needed there: the optional passes compute the whole program, and leave none of these functions.
-/

def tool : String := ".lake/build/bin/hydropus"
def dir : String := "../../tests/usage/"

def call (args : List String) : IO IO.Process.Output := IO.Process.output { cmd := tool, args := args.toArray }

def has (s t : String) : Bool := (s.splitOn t).length > 1

def main : IO Unit := do
  let mut bad := 0
  let inputs : List (List String × String) := [([dir ++ "Sort.lean", "--entry", "third"], "30"), ([dir ++ "lpure/Names.sexp", "-O0"], "78")]
  for printer in ["builtin", "mlir"] do
    for (input, value) in inputs do
      let more := input ++ ["-q", "--llvm-printer", printer]
      let r ← call ("run" :: more)
      if r.exitCode == 3 then throw <| IO.userError s!"NOT TESTED, a tool is missing: {r.stderr}"
      let l ← call ("llvm" :: more)
      -- a definition or a declaration of a function with a plain name of C
      let plain := ["main", "strstr", "strcpy", "exit", "free"].filter fun n => has l.stdout s!"@{n}(" || has l.stdout s!"@\"{n}\"("
      let named := value != "78" || ["main", "strstr", "strcpy", "exit", "free"].all fun n => has l.stdout s!"hyd.{n}"
      let good := r.exitCode == 0 && r.stdout.trimAscii.toString == value && l.exitCode == 0 && has l.stdout "passB.main" && plain.isEmpty && named
      unless good do bad := bad + 1
      IO.println s!"{if good then "ok  " else "FAIL"} {input.headD ""} {printer}: {r.stdout.trimAscii} (exit code {r.exitCode}), LLVM IR {l.stdout.utf8ByteSize} bytes, plain names {plain}, prefix {named}"
      unless good do IO.println s!"{r.stderr.take 1500}\n{l.stderr.take 1500}"
  unless bad == 0 do throw <| IO.userError s!"{bad} cases fail"

#eval main
