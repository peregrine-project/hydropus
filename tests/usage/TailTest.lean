/-!
# Test: a self tail call needs no stack

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/TailTest.lean`. The programs of `Tail.lean` make
10^7 calls and run with a stack of 1 MB, by both fronts, with and without the optional passes. The self tail call must return
at the default options; the call that is not in last position must fail, or the stack is not as small as the test assumes. The other
lines are printed only.
-/

def run1 (dir entry : String) (opts : List String) : IO (String × Bool) := do
  let exe := s!"{dir}/{entry}{"".intercalate opts}"
  let args := #["exe", "../../tests/usage/Tail.lean", "-q", "--entry", entry, "-o", exe, "--llvm-printer", "builtin"]
  let c ← IO.Process.output { cmd := ".lake/build/bin/hydropus", args := args ++ opts.toArray }
  if c.exitCode != 0 then return (s!"{entry} {opts}: not compiled: {c.stderr.take 200}", false)
  let o ← IO.Process.output { cmd := exe, env := #[("HYDROPUS_STACK_MB", some "1")] }
  let good := o.exitCode == 0 && o.stdout.trimAscii == "10000000"
  return (s!"{entry} {opts}: {if good then "returns" else s!"fails with exit code {o.exitCode} {o.stdout.trimAscii}"}", good)

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let mut jobs := []
  for entry in ["selfTail", "notTail", "otherTail"] do
    for opts in [["--front", "kernel"], ["--front", "compiler"], ["--front", "kernel", "-O0"], ["--front", "compiler", "-O0"]] do
      jobs := (entry, opts, ← IO.asTask (prio := .dedicated) (run1 dir.toString entry opts)) :: jobs
  let mut bad := 0
  for (entry, opts, j) in jobs.reverse do
    let (l, good) ← IO.ofExcept j.get
    IO.println l
    let wanted := if entry == "selfTail" && opts.length == 2 then some true else if entry == "notTail" then some false else none
    if wanted.any (· != good) then bad := bad + 1
  unless bad == 0 do throw <| IO.userError s!"{bad} lines are not as expected"
