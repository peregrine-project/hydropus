/-!
# Test of the programs in `Kinds.lean`

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/KindsTest.lean`. Each program is compiled from Lean's
kernel terms and from the compiler's output. A program that is compiled must print the value of its `#guard`; for a refused one the
reason is printed. Each call is a process with a limit of 100 s.

`unionFindArray` from the kernel terms also tests the guard of the optional λ□ passes: without the bound on the paths of a function
(`Middle.Red.pathsOK`) the option `instances` makes the code generator run into the limit.
-/

def file : String := "../../tests/usage/Kinds.lean"

def programs : IO (List (String × String)) :=
  return (← IO.FS.lines file).toList.filterMap fun (l : String) => match l.splitOn " " with
    | ["#guard", n, "==", v] => some (n, v)
    | _ => none

def tool (args : List String) : IO IO.Process.Output :=
  IO.Process.output { cmd := "timeout", args := #["100", ".lake/build/bin/hydropus"] ++ args.toArray }

def run (v : String) (args : List String) : IO String := do
  let o ← tool (args ++ ["-q", "--llvm-printer", "builtin"])
  let m := ((o.stderr.replace "\n" " ").take 420).toString
  return if o.exitCode == 0 then (if o.stdout.trimAscii.toString == v then "yes" else s!"WRONG: {o.stdout}")
    else if o.exitCode == 1 then s!"no: {m}" else s!"CRASH {o.exitCode}: {m}"

def jobs (n v : String) : List (String × IO String) :=
  let entry := ["--entry", "Kinds." ++ n]
  [(n ++ " kernel  ", run v (["run", file] ++ entry)),
   (n ++ " compiler", run v (["run", file, "--front", "compiler"] ++ entry))]

#eval show IO Unit from do
  let all := ((← programs).flatMap fun (n, v) => jobs n v).toArray
  let next ← IO.mkRef 0
  let res ← IO.mkRef (Array.replicate all.size "")
  let worker : IO Unit := do
    for _ in [0:all.size] do
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (_, j) := all[i]? | return
      let r ← try j catch e => pure s!"CRASH: {e}"
      res.modify (·.set! i r)
  let ts ← (List.range 7).mapM fun _ => IO.asTask (prio := .dedicated) worker
  for t in ts do IO.ofExcept t.get
  let mut bad := 0
  for ((l, _), r) in all.zip (← res.get) do
    IO.println s!"{l}  {r}"
    if r.startsWith "WRONG" || r.startsWith "CRASH" then bad := bad + 1
  unless bad == 0 do throw <| IO.userError s!"{bad} wrong values or crashes"
