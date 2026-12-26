import Middle.Inline.Hyd.Driver
import Middle.RouteRR.Rc0.Eval

/-!
# The driver's texts in VeIR's interpreter

One command, from `proof/Middle`, after `lb build Middle.Inline.Hyd.Driver Middle.RouteRR.Rc0.Eval`:

    lb env lean -M 16000 ../../HYD/VeirTest.lean

For each program and each front (the kernel terms, the compiler's output) the driver's own function `RCBDriver.prog` makes the
λpure program with the default options, `RCBDriver.textOf {}` must write a text, and VeIR's interpreter runs the built module.
The value is compared with that of Lean's interpreter, and all memory must be free. The last lines count the results; a line
with `NOT OK` is a wrong text and must not occur. A refusal is not a fault. The lines are also written to
`HYD/out/VEIR-TEST.txt` (not committed).

* The probes: `HYD/DecEq/Probe.lean`, elaborated here by stock Lean.
* A set of larger programs, if its compiled library is found in this checkout or beside it: small instances, and `run 1` for
  the others.

The runtime model is that of VeIR's test harness (`Middle.RouteRR.Rc0.rtH`); nothing here is a theorem.
-/

open Lean Erasure PureVeir.Compiler

namespace HydVeirTest

/-- The text of the default route, then VeIR's run of the module that the text prints. -/
def veir (log : String → IO Unit) (o : RCBDriver.ProgOut) (v : Nat) : IO String := do
  let r : Middle.Inline.Hyd.Route := {}
  let t0 ← IO.monoMsNow
  match RCBDriver.textOf r o with
  | .error e => return s!"refused: no text: {e}"
  | .ok txt =>
    log s!"text of {txt.utf8ByteSize} bytes at {(← IO.monoMsNow) - t0} ms; the module ..."
    match r.emit o.ds with
    | none => return "NOT OK: a text, but no module"
    | some q =>
      log s!"module of {q.C.module.funcs.length} functions at {(← IO.monoMsNow) - t0} ms; VeIR's run ..."
      let s := Middle.RouteRR.Rc0.veirRunRC (2 ^ 40) { C := q.C, ctx := q.b.ctx, mop := q.b.mop }
      log s!"{s} at {(← IO.monoMsNow) - t0} ms"
      return s!"{if s.startsWith s!"value {v}," && s.endsWith "live 0" then "ok" else "NOT OK"}, lean {v}, veir {s}"

/-- A selection, for a run of a part: the environment variable `HYD_VEIR_ONLY=a,b`, or the first line of the file
`HYD/out/VEIR-ONLY`, names the programs (those whose name contains `a` or `b`). With a selection the timings and the premises
of each program are printed too. Without one, all programs run. -/
def onlyNames : IO (List String) := do
  let f : System.FilePath := "../../HYD/out/VEIR-ONLY"
  let s ← match ← IO.getEnv "HYD_VEIR_ONLY" with
    | some s => pure s
    | none => if ← f.pathExists then pure (((← IO.FS.lines f).getD 0 "").trimAscii.toString) else pure ""
  return (s.splitOn ",").filter (· ≠ "")

/-- The third line of `HYD/out/VEIR-ONLY` is `noenv`: the checks of the typed environment are left out. They take most of the time and do
not change the text, so a program that has no result in the time limit gets its value tested in this way. -/
def noEnvChecks : IO Bool := do
  let f : System.FilePath := "../../HYD/out/VEIR-ONLY"
  if ← f.pathExists then return ((← IO.FS.lines f).getD 2 "").trimAscii.toString == "noenv" else return false

/-- The fourth line of `HYD/out/VEIR-ONLY` is `eager`: the driver does not unfold the `@[macro_inline]` functions.
For comparisons. -/
def eagerArgs : IO Bool := do
  let f : System.FilePath := "../../HYD/out/VEIR-ONLY"
  if ← f.pathExists then return ((← IO.FS.lines f).getD 3 "").trimAscii.toString == "eager" else return false

/-- One program at one front, with the driver's default options (`force`: the option of that name). -/
unsafe def one (env : Environment) (e : Lean.Expr) (compiled force : Bool) : IO String := do
  let ctx : Core.Context := { fileName := "<test>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let act : MetaM String := do
    let c := (← Meta.mkAuxDefinitionFor (← mkFreshUserName `_veir_test) e).getAppFn.constName!
    let v ← ofExcept ((← getEnv).evalConst Nat {} c)
    -- `#eval` keeps what is printed until it ends, so the steps go to a file
    let log : String → IO Unit := fun s => do
      let h ← IO.FS.Handle.mk "../../HYD/out/VEIR-TEST.log" .append
      h.putStrLn s!"  {s}"
      h.flush
    log s!"Lean's value {v}"
    match ← RCBDriver.prog e "m4" (if compiled then some c else none) (natext := true) (noenv := ← noEnvChecks) (force := force) (log := log)
        (macros := !(← eagerArgs)) with
    | .error (_, why) => return s!"refused: {(why.take 200).toString}"
    | .ok o =>
      log ("; ".intercalate (o.st.filter fun l => l.startsWith "hyp" || l.startsWith "route" || l.startsWith "theorem"))
      log "the text ..."
      veir log o v
  match ← ((act.run' {} {}).run' ctx { env := env }).toBaseIO with
  | .ok s => pure s
  | .error ex => do pure s!"refused: error: {((← ex.toMessageData.toString).take 200).toString}"

/-- The environment of a Lean file that imports only `Init`. -/
def envOfFile (path : System.FilePath) : IO Environment := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (_, parserState, messages) ← Parser.parseHeader inputCtx
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let opts : Options := Elab.async.set {} false
  let s ← Elab.IO.processCommands inputCtx parserState (Elab.Command.mkState env messages opts)
  if s.commandState.messages.hasErrors then
    for m in s.commandState.messages.toList do IO.println (← m.toString)
    throw (IO.userError s!"{path}: errors")
  return s.commandState.env

/-- The time for one program at one front, in milliseconds: the second line of `HYD/out/VEIR-ONLY`, or two minutes. -/
def limitMs : IO Nat := do
  let f : System.FilePath := "../../HYD/out/VEIR-ONLY"
  if ← f.pathExists then
    match ((← IO.FS.lines f).getD 1 "").trimAscii.toString.toNat? with
    | some n => return n
    | none => return 120000
  else return 120000

/-- `act` in a thread of its own; after `ms` milliseconds the result is `timeout`. The interpreter cannot be stopped, so the
thread goes on until the process ends (`main` ends it). -/
def withLimit (ms : Nat) (act : IO String) : IO String := do
  let task ← IO.asTask (prio := .dedicated) act
  let t0 ← IO.monoMsNow
  while !(← IO.hasFinished task) && (← IO.monoMsNow) - t0 < ms do
    IO.sleep 50
  if ← IO.hasFinished task then
    match task.get with
    | .ok s => pure s
    | .error e => pure s!"refused: error: {e}"
  else
    pure s!"timeout: no result in {ms / 1000} s (from the Lean term to the end of VeIR's run)"

structure Tally where
  good : Nat := 0
  refused : Nat := 0
  forcedOk : Nat := 0
  timeouts : List String := []
  bad : List String := []

def Tally.add (t : Tally) (line res : String) : Tally :=
  if res.startsWith "ok" then { t with good := t.good + 1 }
  else if res.startsWith "refused" then { t with refused := t.refused + 1 }
  else if res.startsWith "timeout" then { t with timeouts := t.timeouts ++ [line] }
  else { t with bad := t.bad ++ [line] }

/-- The programs that run at the same time. The machine is shared: at most 4 threads. A time limit counts from the start of a program. -/
def workers : Nat := 4

unsafe def runAll (out : IO.FS.Handle) (env : Environment) (jobs : List (String × Lean.Expr)) (t : Tally) : IO Tally := do
  let mut t := t
  -- `HYD_VEIR_ONLY=a,b`: only the programs whose name contains `a` or `b`
  let only ← onlyNames
  let limit ← limitMs
  let todo := (jobs.filter fun (name, _) => only.isEmpty || only.any fun o => (name.splitOn o).length > 1).flatMap
    fun (name, e) => [(name, e, false), (name, e, true)]
  -- `workers` programs at a time; each worker takes the next one, and the results are printed in the order of `todo`
  let next ← IO.mkRef 0
  let results ← IO.mkRef (#[] : Array (Nat × List (String × String × Nat)))
  let todoA := todo.toArray
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (name, e, compiled) := todoA[i]? | break
      let way := if compiled then "compiler" else "kernel"
      let t0 ← IO.monoMsNow
      IO.FS.withFile "../../HYD/out/VEIR-TEST.log" .append fun h => h.putStrLn s!"{name}, {way}"
      let s ← withLimit limit (one env e compiled false)
      let mut r := [(s!"{name}|{way}|{s}", s, (← IO.monoMsNow) - t0)]
      -- a refused program once more with `force`: no theorem holds for that text, but it must not be wrong either
      if s.startsWith "refused" then
        let t0 ← IO.monoMsNow
        let s ← withLimit limit (one env e compiled true)
        r := r ++ [(s!"{name}|{way}, force|{s}", s, (← IO.monoMsNow) - t0)]
      results.modify (·.push (i, r))
  let ts ← (List.range workers).mapM fun _ => IO.asTask (prio := .dedicated) worker
  for w in ts do IO.ofExcept w.get
  let done := (← results.get).qsort fun a b => a.1 < b.1
  unless done.size == todoA.size do throw (IO.userError s!"{todoA.size - done.size} programs have no result")
  for (_, r) in done do
    for ((l, s, time), k) in r.zipIdx do
      out.putStrLn l
      IO.println s!"{l}  ({time} ms)"
      t := if k == 0 then t.add l s
        else if s.startsWith "ok" then { t with forcedOk := t.forcedOk + 1 }
        else if s.startsWith "refused" then t
        else if s.startsWith "timeout" then { t with timeouts := t.timeouts ++ [l] }
        else { t with bad := t.bad ++ [l] }
  out.flush
  return t

def probeJobs (env : Environment) : List (String × Lean.Expr) :=
  let ns := env.constants.fold (fun a n _ => match n with
    | .str (.str (.str .anonymous "BenchNew") "Probe") s =>
      if s.startsWith "p" && s.length > 3 && s != "p13_eqTrue" && (((s.drop 1).take 2).toString).isNat then a.push s else a
    | _ => a) (#[] : Array String)
  (ns.qsort (· < ·)).toList.map fun s => (s, mkConst ((`BenchNew.Probe).str s))

/-- The benchmark set: the tiny instance where `driver/Tiny.lean` has one, else `run 1`. -/
def benchJobs (env : Environment) (programs : Array String) : List (String × Lean.Expr) :=
  programs.toList.filterMap fun line =>
    if line.startsWith "#" then none else
    match line.splitOn "|" with
    | name :: module :: _ =>
      let ns := (`BenchNew).str module
      if env.contains (ns.str "tiny") then some (name, mkConst (ns.str "tiny"))
      else if env.contains (ns.str "run") then some (name, mkApp (mkConst (ns.str "run")) (mkRawNatLit 1))
      else none
    | _ => none

unsafe def main : IO Unit := do
  let root : System.FilePath := "../.."
  IO.FS.createDirAll (root / "HYD" / "out")
  enableInitializersExecution
  let out ← IO.FS.Handle.mk (root / "HYD" / "out" / "VEIR-TEST.txt") .write
  let penv ← envOfFile (root / "HYD" / "DecEq" / "Probe.lean")
  let mut t ← runAll out penv (probeJobs penv) {}
  let benches : List System.FilePath := [root / "bench", root / ".." / "bench437" / "bench"]
  match ← benches.findM? fun b => (b / ".lake" / "build" / "lib" / "lean" / "Tiny.olean").pathExists with
  | none => IO.println "benchmark set: no compiled library found (bench/.lake/build/lib/lean/Tiny.olean); skipped"
  | some b =>
    IO.println s!"benchmark set: {b}"
    enableInitializersExecution
    let path ← searchPathRef.get
    searchPathRef.set ((b / ".lake" / "build" / "lib" / "lean") :: path)
    let benv ← importModules #[{ module := `Tiny }] {} (loadExts := true)
    t ← runAll out benv (benchJobs benv (← IO.FS.lines (b / "PROGRAMS"))) t
  let sum := s!"SUMMARY{if ← noEnvChecks then " without the checks of the environment" else ""}: ok {t.good}, refused {t.refused} (of these ok with force: {t.forcedOk}), timeout {t.timeouts.length}, NOT OK {t.bad.length}"
  out.putStrLn sum
  IO.println sum
  for l in t.bad do IO.println s!"NOT OK: {l}"
  for l in t.timeouts do IO.println s!"TIMEOUT: {l}"

end HydVeirTest

#eval HydVeirTest.main
