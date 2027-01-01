/-!
# The table of supported parts of Lean

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/FeaturesTable.lean`. For each program of
`Features.lean`: is it compiled by the kernel front, does the correctness theorem apply; the same for the front `compiler`.
A compiled program is run and its value is compared with that in Lean. Each call is a process with a limit of 120 s.
-/

def file : String := "../../tests/usage/Features.lean"

/-- The programs and their values, from the lines `#guard NAME == VALUE`. The last program has an axiom, so it has no value. -/
def programs : IO (List (String × String)) := do
  let ls := (← IO.FS.lines file).toList.filterMap fun (l : String) => match l.splitOn " " with
    | ["#guard", n, "==", v] => some (n, v)
    | _ => none
  return ls ++ [("axioms", "none")]

def call (n : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd := "timeout", args := #["120",".lake/build/bin/hydropus"] ++ args.toArray ++ #[file, "-q", "--entry", "Features." ++ n] }
  return (o.exitCode, o.stdout.trimAscii.toString, ((o.stderr.replace "\n" " ").take 330).toString)

def compiled (v : String) : UInt32 × String × String → String
  | (0, out, _) => if out == v then "yes" else s!"WRONG: {out}"
  | (1, _, m) => s!"no: {m}"
  | (c, _, m) => s!"CRASH {c}: {m}"

/-- Whether the theorem applies, and the time of `validate`. The exit code 124 is that of `timeout`. -/
def validated (n : String) (args : List String) : IO String := do
  let t ← IO.monoMsNow
  let (c, _, m) ← call n ("validate" :: args)
  let r := if c == 0 then "applies" else if c == 1 then s!"no: {(m.splitOn "apply. ").getLastD m}"
    else if c == 124 then "no result in 120 s" else s!"CRASH {c}: {m}"
  return s!"{r}  ({(← IO.monoMsNow) - t} ms)"

/-- The jobs of one program: the four columns. -/
def jobs (n v : String) : List (IO String) := [
  return compiled v (← call n ["run", "--llvm-printer", "builtin"]),
  validated n [],
  return compiled v (← call n ["run", "--front", "compiler", "--llvm-printer", "builtin"]),
  validated n ["--front", "compiler"]]

/-- Runs all jobs, six at a time. -/
def table : IO Unit := do
  let ps ← programs
  let all := (ps.flatMap fun (n, v) => jobs n v).toArray
  let next ← IO.mkRef 0
  let res ← IO.mkRef (Array.replicate all.size "")
  let worker : IO Unit := do
    for _ in [0:all.size] do
      let i ← next.modifyGet fun i => (i, i + 1)
      let some j := all[i]? | return
      let r ← try j catch e => pure s!"CRASH: {e}"
      res.modify (·.set! i r)
  let ts ← (List.range 6).mapM fun _ => IO.asTask (prio := .dedicated) worker
  for t in ts do IO.ofExcept t.get
  let r ← res.get
  let mut bad := 0
  for ((n, _), i) in ps.zipIdx do
    IO.println s!"{n}\n  kernel    {r[4 * i]!}\n  theorem   {r[4 * i + 1]!}\n  compiler  {r[4 * i + 2]!}\n  theorem   {r[4 * i + 3]!}"
    for k in [0, 1, 2, 3] do
      if (r[4 * i + k]!).startsWith "WRONG" || (r[4 * i + k]!).startsWith "CRASH" then bad := bad + 1
  unless bad == 0 do throw <| IO.userError s!"{bad} wrong values or crashes"

#eval table
