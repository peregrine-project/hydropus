/-!
# Theorems that enter by their statement

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/StatedTest.lean`. The programs are those of `Stated.lean`; the rule by itself is in `StatedRule.lean`.

* a theorem of a mutual block, which the typed environment refuses as it is. The front `.compiler` reads Lean's declarations, in which the block has two names;
* an axiom of the user with the name that the axiom for a theorem would have: the axiom gets another name, and the list names it;
* a program with input and output whose source has such a theorem. The theorem of the class is about Lean's declarations (`classView`), so the axiom is not in them.
-/

/-- The program, the options, and the parts of the answer. -/
def cases : List (String × List String × List String) :=
  let kernel := "The correctness theorem applies (Hydropus.kernel_correct: value)"
  let compiler := "The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with theorems as axioms)"
  let large := "only Lean's kernel has checked them: `Stated.large` (as the axiom `Stated.large._stated_1`)."
  [("mutualPair", ["--front", "kernel"], [kernel]),
    ("mutualPair", ["--front", "compiler"], [compiler, "checked them: `Stated.even` (as the axiom `Stated.even._stated`)."]),
    ("sameName", ["--front", "kernel"], [kernel, large, "All axioms in the program of the theorem: `Stated.large._stated_1`."]),
    ("sameName", ["--front", "compiler"], [compiler, large]),
    ("bothNames", ["--front", "kernel"], [kernel, large, "All axioms in the program of the theorem: `Stated.large._stated_1`, `Stated.large._stated`."]),
    ("bothNames", ["--front", "compiler"], [compiler, large]),
    ("words", ["--io", "program", "--checked"], ["The correctness theorem applies (Hydropus.class_correct: input and output)"])]

def check : String × List String × List String → IO (Option String)
  | (n, options, parts) => do
    let o ← IO.Process.output { cmd := "timeout", args := (["120", ".lake/build/bin/hydropus", "validate", "../../tests/usage/Stated.lean", "-q", "--entry", s!"Stated.{n}"] ++ options).toArray }
    let missing := parts.filter fun p => (o.stdout.splitOn p).length == 1
    return if o.exitCode == 0 && missing.isEmpty then none else some s!"{n}, {options}: exit code {o.exitCode}, missing {missing}\n{((o.stdout ++ o.stderr).take 900).toString}"

#eval show IO Unit from do
  let ts ← cases.mapM fun c => IO.asTask (prio := .dedicated) (check c)
  let bad := (← ts.mapM fun t => IO.ofExcept t.get).filterMap id
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad)
