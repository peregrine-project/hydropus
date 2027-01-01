/-!
# Programs that compute with a proof that the typed environment does not check

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/ProofValueTest.lean`. An instance of `Decidable` has a proof as a field, and the semantics of the
theorem evaluates it. The proof is an axiom of the program if it is not tried. Here the statements of such proofs are no evident propositions (`Bool.Reflects`), so the programs have a
value only since these theorems stay theorems (`Prep.hideThm`). The theorem is the one for the default options: the theorem of the class depends on the time.
-/

/-- The file, the program, the front, and the parts of the answer. -/
def cases : List (String × String × String × List String) :=
  let value (n : Nat) : List String := ["The correctness theorem applies (Hydropus.kernel_correct: value", s!"LeanMN.Eval: the program has the value {n}\n"]
  [("ProofValue", "finEq", "kernel", value 1), ("ProofValue", "finNe", "kernel", value 0), ("ProofValue", "byteEq", "kernel", value 1), ("ProofValue", "byteNe", "kernel", value 0),
    -- the value of this program is a premise that the command does not compute
    ("Features", "floats", "kernel", ["The correctness theorem applies (Hydropus.kernel_correct: value", "`instDecidableEqFin._proof_1._stated`"]),
    ("ProofValue", "finEq", "compiler", ["The correctness theorem applies (Hydropus.compiler_correct"])]

def check : String × String × String × List String → IO (Option String)
  | (file, n, front, parts) => do
    let o ← IO.Process.output { cmd := "timeout", args := #["120", ".lake/build/bin/hydropus", "validate", "--front", front, s!"../../tests/usage/{file}.lean", "-q", "--entry", s!"{file}.{n}"] }
    let missing := parts.filter fun p => (o.stdout.splitOn p).length == 1
    return if o.exitCode == 0 && missing.isEmpty then none else some s!"{n}, {front}: exit code {o.exitCode}, missing {missing}\n{((o.stdout ++ o.stderr).take 600).toString}"

#eval show IO Unit from do
  let ts ← cases.mapM fun c => IO.asTask (prio := .dedicated) (check c)
  let bad := (← ts.mapM fun t => IO.ofExcept t.get).filterMap id
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)
