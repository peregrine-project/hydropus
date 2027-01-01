import Hydropus.Command
import Hydropus.IO.Tree

/-!
# Test: executables with input and output

Run from `proof/Middle` after `lake build Hydropus.Command hydropus Hydropus.IO.Tree`: `lake env lean ../../tests/usage/IOTest.lean`.

The programs are those of `IOPrograms.lean`, which is elaborated here too. Each one is compiled by the function behind the command, and the executable runs
with `HYDROPUS_STATS=1`. The expected output is that of the tree in Lean (`spec`), of the same source in Lean's `IO` (`prog`), or Lean's value of the
function. At the end of each run no object may be live, also when the driver stops early. Some calls go through the shell tool and the command `#hydropus`.
-/

/-! The programs, as if the file `IOPrograms.lean` were written here. -/

open Hydropus.IO

open Lean Elab Command Meta Hydropus

def dir : String := "../../tests/usage/"

/-- The imports of `IOPrograms.lean`, with their extensions. -/
unsafe def importUnsafe : IO Environment := do
  enableInitializersExecution
  importModules #[{ module := `Init }, { module := `Hydropus.IO.Tree }] {} (loadExts := true)
@[implemented_by importUnsafe] opaque importPrograms : IO Environment

/-- The environment with the programs of `IOPrograms.lean`. -/
def programEnv : CommandElabM Environment := do
  let path := dir ++ "IOPrograms.lean"
  let src ← _root_.IO.FS.readFile path
  let ictx := Parser.mkInputContext src path
  let (_, st, msgs) ← Parser.parseHeader ictx
  let env ← importPrograms
  let r ← Elab.IO.processCommands ictx st (Command.mkState env msgs {})
  for m in r.commandState.messages.toList do
    if m.severity == .error then throwError "{← m.toString}"
  return r.commandState.env

/-- What the driver does with the tree at the numbers of the input: the lines that it prints and the exit code. The operation 0 is put, 1 is get, 2 is
get or the end. -/
def spec : Tree → List Nat → List String × UInt32
  | .ret n, _ => ([toString n], 0)
  | .op 0 a k, rs => let (l, c) := spec (k 0) rs; (toString a :: l, c)
  | .op 1 _ _, [] => ([], 8)
  | .op 1 _ k, r :: rs => spec (k r) rs
  | .op 2 _ k, [] => spec (k 0) []
  | .op 2 _ k, r :: rs => spec (k (r + 1)) rs
  | .op _ _ _, _ => ([], 9)

/-- The numbers in a text. -/
def numbersIn (s : String) : List Nat := (s.split (!·.isDigit)).toList.filterMap (·.toString.toNat?)

/-- The counts of `HYDROPUS_STATS`: objects allocated and freed, bytes of the heap, blocks of large numbers allocated and freed. -/
def stats (err : String) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let lines := err.splitOn "\n"
  let a ← lines.find? fun l => (l.splitOn "objects allocated").length > 1
  let b ← lines.find? fun l => (l.splitOn "for large numbers").length > 1
  let [al, fr, _, heap] := numbersIn a | none
  let [na, nf] := numbersIn b | none
  return (al, fr, heap, na, nf)

structure Run where
  args : List String := []
  input : String := ""
  stack : Option String := none
  lines : List String
  code : UInt32 := 0
  /-- A text in the messages. -/
  has : String := ""

/-- A run of an executable. It returns the bytes of the heap. -/
def check (name exe : String) (r : Run) : CommandElabM Nat := do
  let env := #[("HYDROPUS_STATS", some "1")] ++ (r.stack.map fun s => ("HYDROPUS_STACK_MB", some s)).toArray
  let o ← IO.Process.output { cmd := exe, args := r.args.toArray, env } (some r.input)
  let out := String.join (r.lines.map (· ++ "\n"))
  let shown := s!"{name} {r.args} {repr (r.input.take 60).toString}"
  unless o.exitCode == r.code do logError m!"{shown}: exit code {o.exitCode} and not {r.code}: {o.stderr}"
  unless o.stdout == out do logError m!"{shown}: the output is {repr (o.stdout.take 200).toString} and not {repr (out.take 200).toString}"
  unless (o.stderr.splitOn r.has).length > 1 || r.has.isEmpty do logError m!"{shown}: no `{r.has}` in {o.stderr}"
  -- a run that does not start prints no counts
  match stats o.stderr with
  | some (al, fr, heap, na, nf) =>
    unless al == fr && na == nf do logError m!"{shown}: live objects: {al} allocated, {fr} freed; large numbers {na} and {nf}"
    logInfo m!"ok {shown} => {o.exitCode}, {al} objects, heap {heap} bytes"
    return heap
  | none =>
    unless r.code == 7 do logError m!"{shown}: no counts: {o.stderr}"
    logInfo m!"ok {shown} => {o.exitCode} (not started)"
    return 0

/-- Compiles a constant of `env` with the option `io`. -/
def compileIn (env : Environment) (c : Hydropus.Config) (n : Name) (exe : String) : CommandElabM Unit := do
  let old ← getEnv
  setEnv env
  try
    let b ← backend
    let input ← liftTermElabM do
      let e ← if c.io == .program then
          let e ← Term.elabTermEnsuringType (mkIdent n) (some (← inputType c))
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        else mkConstWithFreshMVarLevels n
      inputOf c e
    let a ← liftCoreM <| b c input (.exe exe)
    if let some (m, _) := a.error? then throwError "{n}: {m}"
    let thm := if c.io == .program then "Hydropus.kernel_correct: driver" else "Hydropus.kernel_correct: uses"
    unless a.warnings.any fun w => (w.splitOn s!"for this executable (`{thm}`)").length > 1 do throwError "{n}: the theorem is not named: {a.warnings}"
  finally setEnv old

def nums (l : List Nat) : String := String.join (l.map fun n => toString n ++ "\n")

/-- `spec` of a tree at a list of numbers, as a run. -/
def treeRun (t : Tree) (rs : List Nat) : Run :=
  let (lines, code) := spec t rs
  { input := nums rs, lines, code }

/-! ## The values in Lean -/

unsafe def treeUnsafe (n : Name) : CoreM Tree := do
  let ty := mkConst ``Tree
  let e := Expr.app (mkConst `Hydropus.IO.Prog.tree) (mkConst n)
  MetaM.run' <| Meta.evalExpr Tree ty e
@[implemented_by treeUnsafe] opaque treeOf (n : Name) : CoreM Tree

unsafe def funUnsafe (n : Name) : CoreM (Nat → Nat) := MetaM.run' <| Meta.evalExpr (Nat → Nat) (.forallE `n (mkConst ``Nat) (mkConst ``Nat) .default) (mkConst n)
@[implemented_by funUnsafe] opaque funOf (n : Name) : CoreM (Nat → Nat)

def inEnv {α : Type} (env : Environment) (x : CoreM α) : CommandElabM α := do
  let old ← getEnv
  setEnv env
  try liftCoreM x finally setEnv old

/-- The same `prog` in Lean's `IO`, with the input `s`: what it prints, and its result on the last line. -/
unsafe def leanProgUnsafe (s : String) : CoreM String := do
  let input ← IO.mkRef ({ data := s.toUTF8 } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let p : _root_.IO Nat ← MetaM.run' <| do
    let e ← Term.TermElabM.run' do
      let e ← Term.elabTermEnsuringType (mkIdent `IOPrograms.prog) (some (.app (mkConst ``_root_.IO) (mkConst ``Nat)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    Meta.evalExpr (_root_.IO Nat) (.app (mkConst ``_root_.IO) (mkConst ``Nat)) e
  let r ← _root_.IO.withStdin (.ofBuffer input) <| _root_.IO.withStdout (.ofBuffer output) p
  return String.fromUTF8! (← output.get).data ++ toString r ++ "\n"
@[implemented_by leanProgUnsafe] opaque leanProg (s : String) : CoreM String

/-! ## The tests -/

run_cmd IO.FS.withTempDir (m := CommandElabM) fun tmp => do
  let env ← programEnv
  let exe (n : String) := (tmp / n).toString
  let prog (n : Name) := do
    compileIn env { io := .program } n (exe n.getString!)
    return exe n.getString!
  let tree (n : Name) : CommandElabM Tree := inEnv env (treeOf n)

  -- `prog`: with the input 3 it prints 3 and 4 and gives 6, as the same source in Lean's `IO`
  let p ← prog `IOPrograms.prog
  discard <| check "prog" p { input := "3\n", lines := ["3", "4", "6"] }
  for x in [0, 3, 41, 2 ^ 62 - 1] do
    let lean ← inEnv env (leanProg (nums [x]))
    discard <| check "prog, as in Lean's IO" p { input := nums [x], lines := (lean.splitOn "\n").dropLast }
  -- no response, a response that is too large or no number
  discard <| check "prog" p { input := "", lines := [], code := 8, has := "no response" }
  discard <| check "prog" p { input := "  \n", lines := [], code := 8 }
  for bad in ["9223372036854775808", "99999999999999999999999999", "-1", "3x", "x"] do
    discard <| check "prog" p { input := bad ++ "\n", lines := [], code := 7, has := "a response is" }
  -- the largest response; the program then asks to print 2^63, which the driver refuses
  discard <| check "prog" p { input := "9223372036854775807\n", lines := ["9223372036854775807"], code := 6 }
  discard <| check "prog" p { args := ["3"], lines := [], code := 7 }

  -- the other trees
  let e ← prog `IOPrograms.errProg
  for rs in [[8], [0, 8], [0, 0], [0], [], [1], [5, 9]] do
    discard <| check "errProg" e (treeRun (← tree `IOPrograms.errProg) rs)
  let l ← prog `IOPrograms.loop
  for rs in [[4], [0], [1], []] do
    discard <| check "loop" l (treeRun (← tree `IOPrograms.loop) rs)
  let s ← prog `IOPrograms.sumEnd
  for rs in [[], [0], [1, 2, 3], List.range 50] do
    discard <| check "sumEnd" s (treeRun (← tree `IOPrograms.sumEnd) rs)
  discard <| check "sumEnd" s { input := "9223372036854775806 0", lines := ["9223372036854775806"] }
  discard <| check "sumEnd" s { input := "1 9223372036854775807", lines := [], code := 7 }
  let u ← prog `IOPrograms.unknown
  discard <| check "unknown" u { lines := ["1"], code := 9, has := "not supported" }

  -- a loop over 100,000 responses with a stack of 1 MB: the heap does not grow with the number of responses
  let c ← prog `IOPrograms.checksum
  let t ← tree `IOPrograms.checksum
  let mut heaps : List Nat := []
  for n in [100, 100000, 1000000] do
    let rs := n :: (List.range n).map (· * 7919 % 100003)
    heaps := heaps ++ [← check "checksum" c { treeRun t rs with stack := some "1" }]
  unless heaps.all (· == heaps.head!) do logError m!"the heap grows with the input: {heaps}"
  -- the input ends inside the loop
  discard <| check "checksum" c { treeRun t [5, 1, 2] with stack := some "1" }

  -- functions, compiled once and run at several inputs
  let inputs : List (Name × List Nat) := [(`IOPrograms.fTwo, [0, 1000, 2000]), (`IOPrograms.fConst, [0, 1]), (`IOPrograms.fSucc, [0, 1]),
    (`IOPrograms.fPart, [0, 1, 2]), (`IOPrograms.fIter, [0, 3, 6, 9, 12]), (`IOPrograms.fBranch, [0, 1, 2, 3, 4, 5]),
    (`IOPrograms.fPair, [0, 1, 2, 3]), (`IOPrograms.fPow, [0, 39, 40, 200])]
  for (n, xs) in inputs do
    compileIn env { io := .function } n (exe n.getString!)
    let f ← inEnv env (funOf n)
    for x in xs do
      discard <| check n.getString! (exe n.getString!) { args := [toString x], lines := [toString (f x)] }
  let f := exe "fTwo"
  discard <| check "fTwo" f { args := ["9223372036854775807"], lines := ["9223372036854775809"] }
  for bad in [["9223372036854775808"], ["x"], ["-1"], [""], [], ["1", "2"]] do
    discard <| check "fTwo" f { args := bad, lines := [], code := 7 }

  -- the shell tool
  let tool := ".lake/build/bin/hydropus"
  let cli (args : List String) (code : UInt32) (has : String) : CommandElabM Unit := do
    let o ← IO.Process.output { cmd := tool, args := args.toArray }
    unless o.exitCode == code && ((o.stdout ++ o.stderr).splitOn has).length > 1 do
      logError m!"{args}: exit code {o.exitCode}: {o.stdout}{o.stderr}"
    logInfo m!"ok hydropus {" ".intercalate args} => {o.exitCode}"
  let file := dir ++ "IOPrograms.lean"
  cli ["exe", file, "--entry", "IOPrograms.prog", "--io", "program", "-o", exe "cli-prog"] 0 "Hydropus.kernel_correct: driver"
  discard <| check "cli-prog" (exe "cli-prog") { input := "3\n", lines := ["3", "4", "6"] }
  cli ["exe", file, "--entry", "IOPrograms.fBranch", "--io", "function", "-o", exe "cli-fun"] 0 "Hydropus.kernel_correct: uses"
  discard <| check "cli-fun" (exe "cli-fun") { args := ["7"], lines := ["22"] }
  cli ["run", file, "--entry", "IOPrograms.prog", "--io", "program"] 1 "for `exe`, `mlir`, `llvm` and `validate` only"
  -- `mlir` and `llvm` write the module that `exe` links: each action says the hash of its text, and the file has this hash
  for (n, io) in [("prog", "program"), ("fBranch", "function")] do
    let call (act : String) (more : List String) : CommandElabM String := do
      let args := [act, file, "--entry", "IOPrograms." ++ n, "--io", io, "-v"] ++ more
      let o ← IO.Process.output { cmd := tool, args := args.toArray }
      unless o.exitCode == 0 do logError m!"{args}: exit code {o.exitCode}: {(o.stdout ++ o.stderr).take 600}"
      let some l := (o.stderr.splitOn "\n").find? fun l => (l.splitOn "mlir_hash=").length > 1 | logError m!"{args}: no hash"; return ""
      return ((l.splitOn "mlir_hash=").getLastD "").trimAscii.toString
    let m := exe (n ++ ".mlir")
    let l := exe (n ++ ".ll")
    let h ← call "exe" ["-o", exe (n ++ "-same")]
    let hm ← call "mlir" ["-o", m]
    let hl ← call "llvm" ["-o", l]
    let text ← _root_.IO.FS.readFile m
    unless !h.isEmpty && h == hm && h == hl && h == toString (hash text) do logError m!"{n}: the text of `mlir` is not that of `exe`: {h}, {hm}, {hl}, {hash text}"
    let ir ← _root_.IO.FS.readFile l
    unless (ir.splitOn "passB.main").length > 1 && (ir.splitOn "@\"pg_apply_1\"(").length > 1 do logError m!"{n}: the LLVM IR lacks the entry or `pg_apply_1`, which the driver calls"
    logInfo m!"ok mlir and llvm --io {io}: {text.utf8ByteSize} bytes, hash {h}; LLVM IR {ir.utf8ByteSize} bytes"
  cli ["validate", file, "--entry", "IOPrograms.fBranch", "--io", "function"] 0 "The correctness theorem applies (Hydropus.kernel_correct: uses)"
  cli ["validate", file, "--entry", "IOPrograms.prog", "--io", "program"] 0 "The correctness theorem applies (Hydropus.kernel_correct: driver)"
  cli ["validate", file, "--entry", "IOPrograms.prog", "--io", "program", "--checked"] 0
    "The correctness theorem applies (Hydropus.class_correct: input and output)"
  cli ["exe", file, "--entry", "IOPrograms.fTwo", "--io", "program", "-o", exe "no"] 1 "mismatch"
  -- the command `#hydropus`, with the same options
  let cmd ← _root_.IO.FS.readFile file
  let source := "import Hydropus.Command\n" ++ cmd ++
    s!"\n#hydropus exe IOPrograms.prog with \{ io := .program } to \"{exe "cmd-prog"}\"\n\
      #hydropus exe IOPrograms.fBranch with \{ io := .function } to \"{exe "cmd-fun"}\"\n\
      #hydropus mlir IOPrograms.prog with \{ io := .program } to \"{exe "cmd-prog.mlir"}\"\n\
      #hydropus llvm IOPrograms.fBranch with \{ io := .function } to \"{exe "cmd-fun.ll"}\"\n"
  _root_.IO.FS.writeFile (tmp / "Cmd.lean") source
  let o ← _root_.IO.Process.output { cmd := "lean", args := #[(tmp / "Cmd.lean").toString] }
  unless o.exitCode == 0 do logError m!"#hydropus: {o.stdout}{o.stderr}"
  discard <| check "cmd-prog" (exe "cmd-prog") { input := "3\n", lines := ["3", "4", "6"] }
  discard <| check "cmd-fun" (exe "cmd-fun") { args := ["7"], lines := ["22"] }
  for (a, b) in [("cmd-prog.mlir", "prog.mlir"), ("cmd-fun.ll", "fBranch.ll")] do
    unless (← _root_.IO.FS.readFile (exe a)) == (← _root_.IO.FS.readFile (exe b)) do logError m!"{a}: `#hydropus` and the shell tool write different texts"
  cli ["exe", file, "--entry", "IOPrograms.prog", "--io", "function", "-o", exe "no"] 1 "IOPrograms.prog"
  cli ["exe", file, "--entry", "IOPrograms.prog", "--io", "program", "--numbers", "small", "-o", exe "no"] 1 "its own number functions"
  cli ["exe", dir ++ "lpure/Nat.sexp", "--io", "function", "-o", exe "no"] 1 "needs a Lean program"
  -- the example of the user guide: the first `lean` block after its heading
  let guide ← _root_.IO.FS.readFile "../../doc/GUIDE.md"
  let part := (guide.splitOn "## Programs with input and output").getD 1 ""
  let echo := (((part.splitOn "```lean\n").getD 1 "").splitOn "```").headD ""
  _root_.IO.FS.writeFile (tmp / "Echo.lean") echo
  cli ["exe", (tmp / "Echo.lean").toString, "--entry", "echo", "--io", "program", "-o", exe "echo"] 0 "Hydropus.kernel_correct: driver"
  discard <| check "echo" (exe "echo") { input := "3\n", lines := ["3", "4", "6"] }
  cli ["exe", file, "--entry", "IOPrograms.prog", "--io", "program", "--keep-ast", exe "kit.ast", "-o", exe "kept"] 0 "Hydropus.kernel_correct: driver"
  discard <| check "kept" (exe "kept") { input := "3\n", lines := ["3", "4", "6"] }
  -- the computed premises of the theorems
  cli ["exe", file, "--entry", "IOPrograms.prog", "--io", "program", "--checked", "-v", "-o", exe "cli-checked"] 0 "premises=hold"
  cli ["exe", file, "--entry", "IOPrograms.fTwo", "--io", "function", "--checked", "-v", "-o", exe "cli-checked"] 0 "premises=hold"
  -- terms that the theorem does not cover: a constructor, and a function without a name
  let b ← backend
  for (e, premise) in [(mkConst ``Nat.succ, "plainB"), (.lam `x (mkConst ``Nat) (.bvar 0) .default, "isFunB")] do
    for checked in [false, true] do
      let c : Hydropus.Config := { io := .function, checked }
      let a ← liftCoreM <| b c (.term e) (.exe (exe "form"))
      let said := (a.warnings ++ (a.error?.map (·.1)).toArray).any fun w =>
        (w.splitOn s!"does not apply").length > 1 && (w.splitOn s!"{premise}: ").length > 1 && (w.splitOn "name the term by a definition").length > 1
      unless said && a.error?.isSome == checked do logError m!"{e}, checked := {checked}: {a.warnings} {a.error?.map (·.1)}"
      logInfo m!"ok {e}, checked := {checked}: {premise}"
  logInfo "done"
