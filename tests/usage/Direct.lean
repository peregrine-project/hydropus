import Lean

/-!
# Test: the shell tool without `lake`

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/Direct.lean`. It calls the tool by its path from an empty
directory, with an empty LEAN_PATH, no LEAN_SYSROOT, and a PATH without `lean`. The last cases take something away, and the message must
say what is missing. The cases are independent and run at the same time.
-/

structure Case where
  what : String
  args : List String
  env : Array (String × Option String) := #[]
  code : UInt32
  has : String

def main : IO Unit := do
  let here ← IO.currentDir
  let tool := (← IO.FS.realPath (here / ".lake" / "build" / "bin" / "hydropus")).toString
  let sort := (← IO.FS.realPath (here / ".." / ".." / "tests" / "usage" / "Sort.lean")).toString
  let ll := ["--llvm-printer", "builtin"]
  IO.FS.withTempDir fun tmp => do
    let clean : Array (String × Option String) := #[("LEAN_PATH", some ""), ("LEAN_SYSROOT", none), ("PATH", some "/usr/bin:/bin")]
    let cases : List Case := [
      ⟨"help", ["--help"], #[], 0, "Exit codes"⟩,
      ⟨"a Lean file", ["run", sort, "--entry", "third"], #[], 0, "30"⟩,
      ⟨"a module of the library", ["eval", "LeanToLambdaBox.Erasure.Pure", "--entry", "Erasure.macroInlineFuel"], #[], 0, "65536"⟩,
      ⟨"the options", ["run", sort, "--entry", "third", "--config", "{ optimize := false, translator := .builtin }"], #[], 0, "30"⟩,
      ⟨"no toolchain", ["run", sort, "--entry", "third"] ++ ll, #[("ELAN_HOME", some (tmp / "none").toString)], 3, "elan toolchain install"⟩]
    let jobs ← cases.mapM fun c => do
      let t ← IO.asTask (prio := .dedicated) <| IO.Process.output { cmd := tool, args := c.args.toArray, cwd := tmp, env := clean ++ c.env }
      pure (c, t)
    let mut bad := 0
    for (c, t) in jobs do
      let o ← IO.ofExcept t.get
      let all := o.stdout ++ o.stderr
      if o.exitCode == c.code && (all.splitOn c.has).length > 1 then IO.println s!"ok    {c.what}"
      else
        bad := bad + 1
        IO.println s!"FAIL  {c.what}: exit code {o.exitCode}: {all.take 600}"
    unless bad == 0 do throw <| IO.userError s!"{bad} cases fail"

#eval main
