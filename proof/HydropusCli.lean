import Hydropus.Load
import HydropusNative

/-!
# The shell tool

`lake exe hydropus COMMAND INPUT [--entry NAME] [-o FILE] [options]`. The commands and most options have the names of
Peregrine's. The executable contains Lean, this file, and the compiler `Hydropus.answer` as machine code (`HydropusNative.lean`). The
command `#hydropus` runs the same function in Lean's interpreter (`Hydropus/Load.lean`).
-/

open Lean

namespace Hydropus.Cli

def usage : String := "Usage: hydropus COMMAND INPUT [--entry NAME] [-o FILE] [options]

Commands
  run            compiles and runs the program, and prints its value
  exe            writes an executable. It takes the arguments of the program on its command line, and prints the result
  lib            writes an object file OUT.o with the functions of --entry f,g and a C header OUT.h
  mlir           the module in the LLVM dialect of MLIR, the text of the correctness theorem
  llvm           LLVM IR
  erase          the program in lambda-box, which Peregrine reads
  eval           the value, by an evaluator for lambda-box
  ast box        prints the program in lambda-box
  ast pure       prints the program in lambda-pure
  validate       checks whether the correctness theorem applies, and writes nothing

Input
  FILE.lean      a Lean file
  My.Module      a module that Lake has built
  FILE.ast       a lambda-box file
  FILE.sexp      a lambda-pure file, written by `peregrine lean-ir`

Options
  --entry NAME               the definition to compile (default: main), of type Nat. For run, exe and lib also of a type
                             A → … → B of first-order types: numbers, and inductive types with fields of such types.
                             Then a file FILE.lean needs `import Hydropus.Entry.Val`; run takes no function
  -o, --outfile FILE         the output file
  --from lean|lambdabox|lambdapure   the kind of the input, when the extension does not tell
  --result value|unary|bool|N   for a lambda-box or lambda-pure file: its value is a number (default), a unary
                             number as nat of Rocq, a Boolean (lambda-box only), or it is a function that is
                             applied to the number N
  --front kernel|compiler    starts from kernel terms (default) or from the output of Lean's compiler
  --checked                  computes the premises of the correctness theorem first, and refuses the program if one is false
  --guarantee                compiles a program only if a theorem without an open premise covers it
  --env-fuel N               one more fuel for the check of the typed environment (validate, --checked)
  --time-limit N             the seconds for each check of the premises of a theorem (validate, --checked, --guarantee;
                             default: 300)
  --unfold N                 the unfoldings by which the theorem computes a function that Lean's kernel does not (default: 1000)
  --allow-sorry              compiles a program although a proof that it uses contains `sorry`
  --io function|program      exe, mlir, llvm and validate: input and output. `function`: the entry has the type Nat → Nat,
                             and the executable takes its argument. `program`: the entry has the type
                             Hydropus.IO.Prog Nat, and the executable reads numbers from the standard input and prints
                             numbers. mlir and llvm write the module that exe links with the driver. The theorems
                             speak about the calls of the driver, and not about its C code
  -O0                       turns off the optional passes
  --without NAME             leaves out a pass on lambda-pure; may be repeated
  --passes                   prints the list of these passes for the other options, with a sentence for each; needs no input
  --numbers any|small        numbers of 2^63 or more: functions of the module itself, with a theorem (default), or
                             Lean's run-time system, without one
  --kernels FILE.o           an object file with the seven kernels for these numbers, in place of those in C
  --keep-ast FILE            also writes the lambda-box program
  --fuel N                   the number of steps of eval
  --llvm-printer builtin|mlir   the printer of Hydropus (default) or mlir-translate
  --config TERM              all options as a Lean structure, such as '{ optimize := false }'
  -q, --quiet                no warnings
  -v, --verbose              sizes and times, also of each pass on lambda-pure
  -d, --debug                as -v, with the messages of the Lean file
  -h, --help                 this text

Exit codes: 0; 1 the program is refused or not valid; 2 wrong use, or an input that cannot be read;
3 a tool, the library of Hydropus or the toolchain of Lean is missing; 4 a tool or the compiled program
fails, or the value that eval finds is not a number. An executable of `exe` ends with 6 if its result is not a number."

@[implemented_by enableInitializersExecution]
private opaque allowInitializers : BaseIO Unit

/-- Imports modules with their extensions. Lean asks for the permission before each such import. -/
def importAll (ms : Array Import) : IO Environment := do
  allowInitializers
  importModules ms {} (loadExts := true)

/-- What the command line says. -/
structure Args where
  words : Array String := #[]
  entry : String := "main"
  out : Option String := none
  kind : Option String := none
  config : Option String := none
  /-- The options that change the configuration, in order. -/
  sets : Array (Config → Config) := #[]
  keepAst : Option String := none
  quiet : Bool := false
  verbose : Bool := false
  debug : Bool := false
  /-- print the list of the passes -/
  passes : Bool := false

/-- Stops with a message and an exit code. -/
def die {α : Type} (code : UInt8) (m : String) : IO α := do
  IO.eprintln s!"hydropus: {m}"
  (← IO.getStderr).flush
  IO.Process.exit code

/-! ## The library and the toolchain

The tool may be called by its path, from any directory, without `lake`. Its own location gives the package that it was built in, the
manifest of that package gives the libraries, and `lean-toolchain` gives the toolchain. -/

/-- The directories with the compiled modules of the package in `root` and of the packages of its manifest. -/
def libraryPath (root : System.FilePath) : IO SearchPath := do
  let file := root / "lake-manifest.json"
  let dirs ← if ← file.pathExists then
      match Json.parse (← IO.FS.readFile file) with
      | .error m => die 3 s!"{file}: {m}"
      | .ok j =>
        let str (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
        let packages := root / (str j "packagesDir").getD ".lake/packages"
        let ps := ((j.getObjVal? "packages").bind (·.getArr?)).toOption.getD #[]
        pure <| ps.toList.filterMap fun p => match str p "dir" with
          | some d => some (root / d)
          | none => (str p "name").map fun n =>
            let dir := packages / (String.ofList (n.toList.filter fun c => c != '«' && c != '»'))
            -- a package may lie in a directory of its repository
            match str p "subDir" with
            | some s => dir / s
            | none => dir
    else pure []
  (root :: dirs).map (· / ".lake" / "build" / "lib" / "lean") |>.filterM (·.pathExists)

/-- The directory of the toolchain that the file `lean-toolchain` of the package names, as elan stores it; or that of the `lean` on the path
(`LEAN_SYSROOT` goes first). The tool can only read the modules of the version that it was built with. -/
def toolchain (root : System.FilePath) : IO System.FilePath := do
  if let some r ← IO.getEnv "LEAN_SYSROOT" then if !r.isEmpty then return r
  let file := root / "lean-toolchain"
  let name ← if ← file.pathExists then do pure (← IO.FS.readFile file).trimAscii.toString
    else pure s!"leanprover/lean4:v{Lean.versionString}"
  let elan : Option System.FilePath := match ← IO.getEnv "ELAN_HOME", ← IO.getEnv "HOME" with
    | some d, _ => some d
    | none, some h => some (System.FilePath.mk h / ".elan")
    | none, none => none
  if let some e := elan then
    let d := e / "toolchains" / (name.replace "/" "--").replace ":" "---"
    if ← (d / "lib" / "lean").pathExists then return d
  -- a toolchain that elan does not manage
  let other ← try
      let v ← IO.Process.output { cmd := "lean", args := #["--short-version"] }
      let p ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      pure (if v.exitCode == 0 && p.exitCode == 0 then some (v.stdout.trimAscii.toString, p.stdout.trimAscii.toString) else none)
    catch _ => pure none
  match other with
  | some (v, p) =>
    if v == Lean.versionString then return p
    die 3 s!"the Lean toolchain `{name}` is not found; the `lean` on the path has the version {v}. Install it with \
      `elan toolchain install {name}`, or set LEAN_SYSROOT."
  | none => die 3 s!"the Lean toolchain `{name}` is not found, and there is no `lean` on the path. Install it with \
      `elan toolchain install {name}`, or set LEAN_SYSROOT."

/-- Sets the search path for modules: LEAN_PATH, the libraries of Hydropus, those of the project in the current directory, and those of
Lean. Returns the directory of the toolchain. -/
def setup : IO System.FilePath := do
  -- the tool is `ROOT/.lake/build/bin/hydropus`
  let app ← IO.appPath
  let some root := app.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | die 3 s!"cannot find the library of Hydropus from {app}"
  let sysroot ← toolchain root
  let here ← IO.currentDir
  let own ← libraryPath root
  let users ← if here == root then pure [] else libraryPath here
  initSearchPath sysroot (own ++ users.filter (!own.contains ·))
  unless ← (← searchPathRef.get).anyM fun d => (modToFilePath d backendModule "olean").pathExists do
    die 3 s!"the library of Hydropus is not found: no module `{backendModule}` in {root / ".lake" / "build" / "lib" / "lean"} or in LEAN_PATH. The tool \
      finds it from its own place, {app}; do not copy it, but make a link to it. If the library is not built, run \
      `lake build Hydropus.Backend` in {root}."
  return sysroot

partial def parse (a : Args) : List String → Except String Args
  | [] => .ok a
  | "--entry" :: n :: r => parse { a with entry := n } r
  | "-o" :: f :: r => parse { a with out := some f } r
  | "--outfile" :: f :: r => parse { a with out := some f } r
  | "--from" :: k :: r =>
    if k == "lean" || k == "lambdabox" || k == "lambdapure" then parse { a with kind := some k } r
    else .error s!"--from {k}: `lean`, `lambdabox` or `lambdapure`"
  | "--result" :: k :: r =>
    let set (v : PureResult) := parse { a with sets := a.sets.push fun c => { c with result := v } } r
    match k, k.toNat? with
    | "value", _ => set .value
    | "unary", _ => set .unary
    | "bool", _ => set .bool
    | _, some n => set (.apply n)
    | _, none => .error s!"--result {k}: `value`, `unary`, `bool` or a number"
  | "--front" :: k :: r => match k with
    | "kernel" => parse { a with sets := a.sets.push fun c => { c with front := .kernel } } r
    | "compiler" => parse { a with sets := a.sets.push fun c => { c with front := .compiler } } r
    | _ => .error s!"--front {k}: `kernel` or `compiler`"
  | "--llvm-printer" :: k :: r => match k with
    | "mlir" => parse { a with sets := a.sets.push fun c => { c with translator := .mlir } } r
    | "builtin" => parse { a with sets := a.sets.push fun c => { c with translator := .builtin } } r
    | _ => .error s!"--llvm-printer {k}: `mlir` or `builtin`"
  | "--numbers" :: k :: r => match k with
    | "any" => parse { a with sets := a.sets.push fun c => { c with numbers := .any } } r
    | "small" => parse { a with sets := a.sets.push fun c => { c with numbers := .small } } r
    | _ => .error s!"--numbers {k}: `any` or `small`"
  | "--io" :: k :: r => match k with
    | "function" => parse { a with sets := a.sets.push fun c => { c with io := .function } } r
    | "program" => parse { a with sets := a.sets.push fun c => { c with io := .program } } r
    | _ => .error s!"--io {k}: `function` or `program`"
  | "--kernels" :: f :: r => parse { a with sets := a.sets.push fun c => { c with kernels := some f } } r
  | "--fuel" :: n :: r => match n.toNat? with
    | some k => parse { a with sets := a.sets.push fun c => { c with fuel := k } } r
    | none => .error s!"--fuel {n}: a number"
  | "--env-fuel" :: n :: r => match n.toNat? with
    | some k => parse { a with sets := a.sets.push fun c => { c with envFuel := some k } } r
    | none => .error s!"--env-fuel {n}: a number"
  | "--time-limit" :: n :: r => match n.toNat? with
    | some k => parse { a with sets := a.sets.push fun c => { c with timeLimit := k } } r
    | none => .error s!"--time-limit {n}: a number"
  | "--unfold" :: n :: r => match n.toNat? with
    | some k => parse { a with sets := a.sets.push fun c => { c with unfold := k } } r
    | none => .error s!"--unfold {n}: a number"
  | "--checked" :: r => parse { a with sets := a.sets.push fun c => { c with checked := true } } r
  | "--guarantee" :: r => parse { a with sets := a.sets.push fun c => { c with guarantee := true } } r
  | "--allow-sorry" :: r => parse { a with sets := a.sets.push fun c => { c with allowSorry := true } } r
  | "-O0" :: r => parse { a with sets := a.sets.push fun c => { c with optimize := false } } r
  | "--without" :: n :: r => parse { a with sets := a.sets.push fun c => { c with without := c.without ++ [n] } } r
  | "--passes" :: r => parse { a with passes := true } r
  | "--keep-ast" :: f :: r => parse { a with keepAst := some f } r
  | "--config" :: t :: r => parse { a with config := some t } r
  | "-q" :: r | "--quiet" :: r => parse { a with quiet := true } r
  | "-v" :: r | "--verbose" :: r => parse { a with verbose := true } r
  | "-d" :: r | "--debug" :: r => parse { a with verbose := true, debug := true } r
  | w :: r => if w.startsWith "-" then .error s!"unknown option, or an option without its argument: {w}"
    else parse { a with words := a.words.push w } r

/-- The request of the words `COMMAND INPUT`, and the input. -/
def action (a : Args) : Except String (Action × String) :=
  let file := a.out
  match a.words.toList with
  | ["run", i] => .ok (.run, i)
  | ["exe", i] => .ok (.exe (file.getD ((a.entry.splitOn ".").getLastD "main")), i)
  | ["lib", i] => match file with
    | some f => .ok (.lib f, i)
    | none => .error "`lib` needs the option -o: with `-o m` it writes m.o and m.h"
  | ["mlir", i] => .ok (.mlir file, i)
  | ["llvm", i] => .ok (.llvm file, i)
  | ["erase", i] => .ok (.erase file, i)
  | ["eval", i] => .ok (.eval, i)
  | ["validate", i] => .ok (.validate, i)
  | ["ast", "box", i] => .ok (.astBox, i)
  | ["ast", "pure", i] => .ok (.astPure, i)
  | [] => .error "no command"
  | [w] => .error s!"no input for `{w}`"
  | w :: _ => .error s!"unknown command, or too many arguments: {w}"

/-- Runs an action of `MetaM` over an environment. -/
def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<hydropus>", fileMap := default, maxRecDepth := 10000, maxHeartbeats := 0 }
  return (← x.toIO ctx { env }).1

/-- The configuration of `--config`. -/
def configOf (t : String) : IO Config := do
  let env ← importAll #[{ module := `Init }, { module := `Hydropus.Config }]
  match Parser.runParserCategory env `term t "<--config>" with
  | .error m => die 2 s!"--config: {m}"
  | .ok stx =>
    let go : MetaM (Except String Config) := do
      try return .ok (← (evalConfig ⟨stx⟩).run')
      catch ex =>
        let log ← (← Core.getMessageLog).toList.mapM fun m => m.data.toString
        let m ← ex.toMessageData.toString
        return .error ("\n".intercalate (if log.isEmpty then [m] else log))
    match ← runMeta env go with
    | .ok c => return c
    | .error m => die 2 s!"--config: {m}"

/-- The environment after a Lean file. Its errors are printed. The equations for arrays and words are imported beside the imports of the
file, since the compiler looks for them in this environment. The file has to mean the same as without them, so they are left out

* for a file that starts with `module`, which cannot import them: they are no `module`;
* for a file with `prelude`, which chooses what it takes from Lean and can have its own declarations with the names of Lean's;
* if the file has errors with them, for example because it declares a name that they import. Then it is read again as it is. -/
def elabFile (a : Args) (path : String) : IO Environment := do
  let src ← try IO.FS.readFile path catch _ => die 2 s!"cannot read the file {path}"
  let ictx := Parser.mkInputContext src path
  let (header, st, msgs) ← Parser.parseHeader ictx
  let header : Elab.HeaderSyntax := header
  let read (imports : Array Import) : IO (MessageLog × Environment) := do
    allowInitializers -- for each import, as in `importAll`
    let (env, msgs) ← Elab.processHeaderCore header.startPos imports header.isModule {} msgs ictx
    if msgs.hasErrors then return (msgs, env)
    let r ← Elab.IO.processCommands ictx st (Elab.Command.mkState env msgs {})
    return (r.commandState.messages, r.commandState.env)
  -- without `prelude` the imports have `Init`
  let noInit := header.imports.size == (header.imports (includeInit := false)).size
  let first? ← if header.isModule || noInit then pure none else some <$> read (header.imports.push { module := equationsModule })
  let (msgs, env) ← match first? with
    | some r => if r.1.hasErrors then read header.imports else pure r
    | none => read header.imports
  for m in msgs.toList do
    if m.severity == .error || a.debug || (m.severity == .warning && !a.quiet) then IO.eprint (← m.toString)
  if msgs.hasErrors then die 1 s!"{path} has errors"
  return env

/-- The kind of an input: a λ□ or λpure file (the compiler tells them apart by the text), a Lean file, or a module. -/
def kindOf (a : Args) (i : String) : IO String := do
  match a.kind with
  | some k => return if k == "lean" && !i.endsWith ".lean" then "module" else k
  | none =>
    if i.endsWith ".ast" then return "lambdabox"
    if i.endsWith ".sexp" then return "lambdapure"
    if i.endsWith ".lean" then return "lean"
    if i.endsWith ".v" || i.endsWith ".agda" then
      die 2 s!"{i}: Peregrine makes the lambda-box file of a Rocq or Agda program: `peregrine erase {i} -o program.ast`"
    if i.any (· == '/') then die 2 s!"{i}: the kind of the input is not known; use --from"
    return "module"

/-- The environment and the entry of a Lean input. -/
def leanInput (a : Args) (kind i : String) : IO Environment := do
  if kind == "lean" then elabFile a i else
  try importAll #[{ module := i.toName }, { module := equationsModule }] catch _ =>
  -- a module that declares a name of the equations is read without them, as in `elabFile`
  try importAll #[{ module := i.toName }]
  catch ex => die 2 s!"cannot import the module {i}: {ex}\nBuild it with `lake build {i}`."

def report (a : Args) (r : Answer) : IO UInt32 := do
  if a.verbose then for l in r.trace do IO.eprintln s!"hydropus: {l}"
  unless a.quiet do for w in r.warnings do IO.eprintln s!"hydropus: warning: {w}"
  if let some (m, code) := r.error? then
    IO.eprintln s!"hydropus: {m}"
    return code
  unless r.out.isEmpty do IO.println r.out
  return 0

def run (a : Args) : IO UInt32 := do
  let options : IO Config := do
    let c0 ← match a.config with
      | some t => configOf t
      | none => pure {}
    let c := a.sets.foldl (fun c f => f c) c0
    return if a.verbose then { c with passStats := true } else c
  if a.passes then
    unless a.words.isEmpty do die 2 "`--passes` prints the list of the passes, and takes no command and no input"
    return ← report a (← runMeta (← mkEmptyEnvironment) (native (← options) (.file "") .passes))
  let (act, i) ← match action a with
    | .ok r => pure r
    | .error m => die 2 s!"{m}\n\n{usage}"
  let kind ← kindOf a i
  let c ← options
  if kind == "lambdabox" || kind == "lambdapure" then
    if act matches .lib _ then die 2 "`lib` needs a Lean program"
    let env ← mkEmptyEnvironment
    if let some f := a.keepAst then
      let r ← runMeta env (native c (.file i) (.erase (some f)))
      if r.error?.isSome then return ← report a r
    return ← report a (← runMeta env (native c (.file i) act))
  let env ← leanInput a kind i
  let ns := if act matches .lib _ then (a.entry.splitOn ",").map (·.trimAscii.toString.toName) else List.cons a.entry.toName List.nil
  for n in ns do unless env.contains n do die 1 s!"there is no definition `{n}` in {i} (option --entry)"
  let n := ns.headD .anonymous
  let go : MetaM UInt32 := do
    let input ← try
        if act matches .lib _ then libraryInput c ns else
        -- a program with input and output may be written for every monad with the operations, and is elaborated at `Prog`
        let e ← if c.io == .program then
            -- an error of the elaborator is thrown, and does not leave `sorry` in the term
            (Elab.Term.withoutErrToSorry do
              let e ← Elab.Term.elabTermEnsuringType (mkIdent n) (some (← inputType c))
              Elab.Term.synthesizeSyntheticMVarsNoPostponing
              instantiateMVars e : Elab.TermElabM Expr).run'
          else Meta.mkConstWithFreshMVarLevels n
        inputOf c e
      catch ex =>
      IO.eprintln s!"hydropus: `{n}`: {← ex.toMessageData.toString}"
      return 1
    if let some f := a.keepAst then
      let r ← native c input (.erase (some f))
      if r.error?.isSome then return ← report a r
    report a (← native c input act)
  runMeta env go

end Hydropus.Cli

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.any (fun w => w == "-h" || w == "--help") then
    IO.println Hydropus.Cli.usage
    return if args.isEmpty then 2 else 0
  match Hydropus.Cli.parse {} args with
  | .error m => Hydropus.Cli.die 2 s!"{m}\n\n{Hydropus.Cli.usage}"
  | .ok a =>
    try
      let sysroot ← Hydropus.Cli.setup
      let code ← Hydropus.Cli.run { a with sets := a.sets.push fun c => if c.leanRoot.isNone then { c with leanRoot := sysroot.toString } else c }
      -- a check that has passed its time limit may still run in its thread, and the end of `main` would wait for it
      (← IO.getStdout).flush
      (← IO.getStderr).flush
      IO.Process.exit code.toUInt8
    catch ex => Hydropus.Cli.die 4 (toString ex)
