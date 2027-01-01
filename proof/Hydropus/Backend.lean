import Hydropus.Accept
import Hydropus.ArrOption
import Hydropus.EndTheorems
import Hydropus.Guaranteed
import Hydropus.Entry.Proved
import Hydropus.IO.Check
import Hydropus.Print.LlvmRead
import Hydropus.SizeLines
import Hydropus.Write
import LBBoundary.Parse.Program
import Middle.Inline.Hyd.Proofs
import Middle.Inline.Pass.Stats
import Middle.Shrink.Red.Stats

/-!
# The one function behind `#hydropus` and the shell tool

`answer` takes the options, a term or a λ□ file, and a request, and gives the answer. The commands load this module into an
environment of its own (`Hydropus/Command.lean`).
-/

open Lean Lean.Compiler.LCNF Erasure

namespace Hydropus

/-! The messages name the four theorems of `EndTheorems.lean`, each with the part that applies. The names are checked here. -/

/-- `kernel_correct`, with the fields of `KernelRight` that the message is about. -/
def kernelThm (part : String) : String := s!"{``Hydropus.kernel_correct}: {part}"
def compilerThm (source : String) : String := s!"{``Hydropus.compiler_correct}, for {source}"
def fileThm : String := toString ``Hydropus.file_correct
def classThm (part : String) : String := s!"{``Hydropus.class_correct}: {part}"

/-- Time in ms since `t`. -/
def since (t : Nat) : IO Nat := return (← IO.monoMsNow) - t

/-- The names of the optional passes on λ□ and of all passes on λpure, for the option `without`. -/
def passNames : List String := Middle.Red.boxPasses.map (·.1) ++ (({} : Middle.Inline.Hyd.Route).allItems.flatMap (·.names)).eraseDups

/-- The passes that the options ask for, in the order of the run, with a sentence for each. -/
def passList (c : Config) : String :=
  String.join ((Middle.Red.boxPasses.filter (·.2.1 c.route.box)).map fun p => s!"{p.1} (on λ□): {p.2.2}\n") ++ Middle.Inline.Passes.describe c.route.items

/-- The lines of the option `passStats` for the optional passes on λ□, for the program `L` before M1–M9 and the keep set `K`. -/
def boxLines (c : Config) (L : GlobalDeclarations × LBTerm) (K : Middle.LBoxNat.Keep := Middle.LBoxNat.natKeep) : IO (Array String) :=
  if c.passStats then Middle.Red.boxStats K c.route.box rounds L else return #[]

/-- The λ□ program of a compiled term before M1–M9, as the front gives it to them: `lcnfPure` starts from its own program, the other ways are those of `kernelPure` and `lboxToPure`. -/
def Compiled.beforeM {c : Config} (p : Compiled c) : GlobalDeclarations × LBTerm :=
  match p.lcnf with
  | .ok _ => p.box
  | .error _ =>
    let L := Middle.EtaOps.etaOps p.box
    Middle.Unrec.unrecProg rounds (match p.source? with
      | some s => (Middle.Word.stageFor s.src).f L
      | none => L)

/-- The lines of the option `passStats` for the λpure program `ds` that the front makes. If the check of the counted program refuses the program with the copies
for function arguments, the text is that of the route without them (`Route.ds`), and these lines are still about the first try. -/
def passLines (c : Config) (ds : Array (Decl .impure)) : IO (Array String) :=
  if c.passStats then c.route.passStats ds else return #[]

/-- `passLines` for a program with arrays, byte arrays or strings. The lines are about the first list of `Config.arrayPasses`. -/
def passLinesArr (c : Config) (p : Middle.Inline.Arr.ArrProg) : IO (Array String) :=
  if c.passStats then c.route.passStats p.ds (Middle.Inline.Arr.keepOf p) else return #[]

/-- The answer to a failure. -/
def Failure.answer (f : Failure) : Answer := { error? := some (toString f, f.code) }

/-- Writes a text to a file, or gives it as the result. -/
def deliver (a : Answer) (file : Option String) (text : String) : IO Answer := do
  match file with
  | some f => IO.FS.writeFile f text; return a
  | none => return { a with out := text }

/-- The number that a value of λ□ stands for: a machine number, or a constructor chain of `nat`. -/
partial def numberOf (t : LBTerm) : Option Nat :=
  match AsmNat.dec t with
  | some n => some n
  | none => match t with
    | .construct i 0 _ => if i.mutualBlockName.2.toLower == "nat" then some 0 else none
    | .app (.construct i 1 _) x => if i.mutualBlockName.2.toLower == "nat" then (numberOf x).map (· + 1) else none
    | _ => none

/-- The value of a λ□ program by the evaluator `evalS`. -/
def evaluate (c : Config) (p : GlobalDeclarations × LBTerm) : Answer :=
  match LcnfProof.PassB.N.evalS LcnfProof.PassB.N.RNatS c.fuel p.1 p.2 with
  | none => { error? := some (s!"no value after {c.fuel} steps (option `fuel`), or the program is stuck", 4) }
  | some v => match numberOf v with
    | some n => { out := toString n }
    | none => { out := (Serialize.to_sexpr v).toString }

/-- The λ□ program without axioms that Peregrine reads: `Nat` is an inductive type, and numbers are in unary. -/
def eraseText (e : Lean.Expr) : CoreM (Except Refusal String) := do
  try
    let (p, _) ← eraseEntry (RCBDriver.natExternView (EnvView.ofEnvironment (← getEnv))) { nat := .peano, extern := .preferLogical } e
    match LBBoundary.Parse.printProgram? p with
    | .ok s => return .ok s
    | .error m => return .error ⟨"printer of λ□", m⟩
  catch ex => return .error ⟨"front", ← ex.toMessageData.toString⟩

/-- `f.stats` beside `f.mlir`. -/
def statsFile (file : String) : String := (System.FilePath.withExtension file "stats").toString

/-- **The program of `validate`**: what `run` makes of it with the same options (`acceptOutput`), and whether the theorem says something about its runs (`modelOK`). An error of the
first kind is the answer of `run`, and of the second one is a program that runs without a theorem. -/
abbrev Valid (c : Config) : Type := Except Failure (Output × Accepted c .exe)

/-- The decision for the program `o?` of a route. -/
def validOK (c : Config) (o? : Except Refusal Output) (kind : Unit → Kind := fun _ => .number) : IO (Valid c) := (do
  let o ← match o? with
    | .ok o => pure o
    | .error r => throw (.refused r)
  let a ← acceptOutput c .exe o kind
  match modelOK o with
  | .ok o => return (o, a)
  | .error r => throw (.refused r) : M (Output × Accepted c .exe)).run

/-- The answer of `run` to a program that it refuses; nothing if it accepts the program. `validate` asks this before it speaks about a theorem. -/
def refusedByRun (c : Config) (o? : Except Refusal Output) (kind : Unit → Kind := fun _ => .number) : IO (Option Failure) := do
  match o? with
  | .error r => return some (.refused r)
  | .ok o => match ← (acceptOutput c .exe o kind).run with
    | .ok _ => return none
    | .error f => return some f

/-- The line of `validate` for a program that `run` accepts and `mlir` does not. -/
def mlirLine {c : Config} {t : Target} (a : Accepted c t) : List String :=
  match checkPrintable .mlir a.code with
  | .ok _ => .nil
  | .error r => .cons s!"The command `mlir` refuses this program, and `run`, `exe` and `llvm` do not: {r}" .nil

/-- What to do with the code of a program: the actions that need it. -/
def withCode (c : Config) (act : Action) (code? : M (Accepted c act.target)) (a : Answer) : CoreM Answer := do
  let t ← IO.monoMsNow
  let done (r : Except Failure Answer) : CoreM Answer := do
    match r with
    | .ok a => return { a with trace := a.trace.push s!"tools_ms={← since t}" }
    | .error f => return { f.answer with warnings := a.warnings, trace := a.trace }
  let code ← match ← code?.run with
    | .ok x => pure x
    | .error f => return { f.answer with warnings := a.warnings, trace := a.trace }
  let mut a := a
  if act.writes then
    -- the hash tells that two actions, such as `mlir` and `exe`, have the same text
    a := { a with trace := a.trace ++ #[s!"printable_ms={← since t}", s!"mlir_hash={hash code.code.text}"] }
  match act, code with
  | .mlir file, code =>
    if let some f := file then IO.FS.writeFile (statsFile f) ("\n".intercalate a.trace.toList ++ "\n")
    deliver a file code.code.text
  | .llvm (some f), code => done (← (do writeLlvm c (t := .llvm) (by decide) code f; return a : M Answer).run)
  | .llvm none, code => done (← (ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
      writeLlvm c (t := .llvm) (by decide) code (dir / "prog.ll")
      return { a with out := ← IO.FS.readFile (dir / "prog.ll") } : M Answer).run)
  | .exe f, code => done (← (do writeExe c code f; return a : M Answer).run)
  | .lib f, code => done (← (do writeExe c code f (lib := true); return a : M Answer).run)
  | .run, code => done (← (do return { a with out := ← runCode c code } : M Answer).run)
  | _, _ => return a

/-- **The option `checked`: the decision is that of `validate`.** `a` is the answer of `validate` to the same program. If it is a refusal, the other commands refuse the program with its text
and its exit code. -/
def checkedRefusal (a : Answer) : Option Answer :=
  a.error?.map fun (w, n) => { a with out := "", error? := some (toString (Failure.refused ⟨"the correctness theorem does not apply (option `checked`)", w⟩), n) }

/-- The warning for a program that does not get the module for numbers of any size, and the line for the statistics. -/
def numbersWarning (o : Output) : Array String :=
  match o.why with
  | none => #[]
  | some m => #[s!"numbers of 2^63 or more are those of Lean's run-time system, and the correctness theorem says nothing about a run that makes \
      one: {m} (option `numbers`)"]

def numbersTrace (o : Output) : String := s!"numbers={if o.big then "any" else "small"}"

/-- The function that gives the text of an output. -/
def textLine (o : Output) : String :=
  if o.whole then "textWholeT gives a text: the whole module" else
  if o.big then "textT gives a text: the part of the module that a run can reach" else
  "Route.text gives a text; written is the part of the module that a run can reach, if it passes partB"

/-- The kernels of the primitives on arrays of words (`PureVeir.arrCalls`) that the text of a module with its own number functions names. -/
def arrKernelsOf (o : Output) : List String :=
  if o.big then (PureVeir.arrCalls.map (·.kernel)).filter fun k => (o.text.splitOn k).length > 1 else []

/-- What `validate` says about these kernels. -/
def arrLine (o : Output) : String :=
  match arrKernelsOf o with
  | .nil => ""
  | ks => s!" The module also names {", ".intercalate (ks.map (s!"`{·}`"))}, linked for primitives on arrays of words: with its contract (`KernelSpec`) \
      the failure of the model is not one of its contract (`Output.CorrectArr`); without it a call of the primitive fails in the model."

/-- **Which of the conclusions `Output.Correct` has for an output**, for `validate`. With input or output the entry returns no number, and the conclusion is `Output.Runs` for the
driver. -/
def conclusionLine (o : Output) (io : InputMode := .none) : String :=
  (if o.whole then (match io with
    | .none => "Conclusion (Route.CorrectBig): the program returns its number, of any size, or an operation of the model fails."
    | .function => "Conclusion (Output.Runs): the function returns its number, of any size, for the argument that is passed, or an operation of the model fails."
    | .program | .data => "Conclusion (Output.Runs): the driver gets the operations of the program and its result from the module, or an operation of the model fails, and then \
        nothing is stated. The entry of the module returns no number. The C code of the driver is not part of the theorem.") ++
      " It assumes the contract of the two allocators and of the seven kernels that are linked."
  else if o.big then "Conclusion (Route.CorrectPart): the program returns its number, of any size, or an operation of the model fails. It assumes the \
    contract of those of the two allocators and the seven kernels that the module names."
  else s!"Conclusion (Route.Correct): for numbers below 2^63{match o.why with
    | some m => s!", since the module for numbers of any size is refused: {m}"
    | none => " (option `numbers`)"}. The theorem says nothing about a run that makes a larger number.") ++ arrLine o

/-- A line of `validate`. -/
def premiseLine (holds : Bool) (name detail : String) : String :=
  s!"{if holds then "holds" else "FAILS"}  {name}{if holds || detail.isEmpty then "" else s!": {detail}"}"

/-- A constant of the user's program, or the text of a message, for a message. -/
def showDefShort (n : Name) : String :=
  if Middle.Inline.Hyd.Prep.isMessage n then s!"the text {repr (n.getString!)}" else s!"`{n}`"

/-- The first names of a list, and how many more there are. -/
def showSome (l : List String) (max : Nat := 4) : String :=
  ", ".intercalate (l.take max) ++ if l.length > max then s!" and {l.length - max} more" else ""

/-- What `validate` says of the compiled bodies of a program with nested types: `eqns` are the equation theorems (`eqnNames`), whose proofs Lean's kernel has checked
(`RCBDriver.Proofs.Report.more`). -/
def eqnsLine (eqns : List Name) : List String :=
  if eqns.isEmpty then List.nil else
    List.cons s!"eqnsB holds: each compiled body is convertible to the right side of the equation theorem of its function. Lean's kernel has checked these theorems: \
      {showSome (eqns.map (s!"`{·}`"))}. That the body and the function have the same value is not part of the theorem." List.nil

/-- The answer of `validate` for the front `.compiler` and a program without replacements: the hypotheses of `Hydropus.compiler_correct` for the kernel term,
or for this term with theorems as axioms, or the one that fails. `r` is the result of `Compiled.hypotheses`, and `verdict` says what Lean's kernel has checked
(`RCBDriver.Proofs.Report.verdict`), and `r?` is the program for `validOK`. -/
def validateCompiler {c : Config} (p : Compiled c) (r? : Valid c) (verdict : String) (r : Except String Compiled.Covered) : Answer :=
  let proofs := s!"The theorems of the program: {verdict}"
  let sizes := sizeLinesC p.pure.get.toOption
  match p.lcnf with
  | .error w => { error? := some ("\n".intercalate (s!"The correctness theorem does not apply.\n{premiseLine false (lcnfWhy w) ""}\nThe text that the \
      command writes is not that of the theorem.\n{proofs}" :: sizes), 1) }
  | .ok _ =>
    let o? := r?.toOption.map (·.1)
    let program := [premiseLine true "lcnfPure gives a program" "",
      premiseLine o?.isSome ((o?.map textLine).getD "the code generator gives a text") ""]
    let carried (moved : Nat) := if moved == 0 then List.nil else
      List.cons s!"Proofs in the functions of the program that are theorems of their own in the program of the theorem: {moved}. Lean's kernel has checked them, and that each such \
        function is equal to the old one by definition." List.nil
    let applies (thm : String) (value : ValueTest) (lines : List String) : Answer :=
      { out := s!"The correctness theorem applies ({thm}).\n" ++
          "\n".intercalate (program ++ [premiseLine true "natDeclB" "", premiseLine true "wcheck" "", premiseLine true "adeqGen" "",
            premiseLine true "certB" ""] ++ lines ++ value.lines "SrcEval, IsNatVal" ++ ["The theorem uses the axiom Cardinal.exists_inaccessibles.", proofs] ++
            sizes ++ ((r?.toOption.map (mlirLine ·.2)).getD .nil) ++ (o?.map conclusionLine).toList) }
    if let .error w := r? then
      { error? := some ("\n".intercalate (s!"The correctness theorem says nothing about this program. {w}" :: proofs :: sizes), 1) }
    else match r with
    | .error w => { error? := some ("The correctness theorem does not apply.\n" ++
        "\n".intercalate (program ++ [premiseLine false w "", proofs] ++ sizes), 1) }
    | .ok (.assumed as data _ value moved) =>
      let line := s!"In the program of the theorem these are {assumedText}: {showSome (as.map (·.show showDefShort)) 100}."
      let more := if data.isEmpty then List.nil else
        List.cons s!"The theorem says nothing if the program computes with one of these axioms: {showSome (data.map showDefShort) 100}." List.nil
      applies (compilerThm "the kernel term with theorems as axioms") value (List.cons line more ++ carried moved)
    | .ok (.nested types eqns value) =>
      let types := s!"The nested types are {showDefs types}. The program is compared with a translation without them: corrUnaryB, unaryB and recsB hold."
      let run := match value with
        | .proved n => List.cons s!"unaryValue: the program has the value {n}. A function by well-founded recursion is checked for the calls of this run." List.nil
        | _ => List.nil
      applies (compilerThm "the kernel term with nested types") value (List.cons types (eqnsLine eqns ++ run))
    | .ok (.direct value moved) => applies (compilerThm "the kernel term") value (carried moved)
    | .ok (.replaced _ _ value) => applies (compilerThm "the kernel term") value List.nil

/-- The warnings for functions with an `@[implemented_by]` target that the program does not use (`logicalDefs`): those without a theorem, and those
with one (`@[hydropus_impl]`), with the reason from the source `o`. -/
def logicalWarning (env : Environment) (o : RCBDriver.Source) (l : List (Name × Name)) : Array String :=
  let (proved, l) := l.partition fun (f, _) => env.contains (Middle.Inline.Hyd.Repl.implEqName f)
  let why (f g : Name) : String :=
    if !((env.find? g).any (· matches .defnInfo _)) then "the target is `partial`, `unsafe` or `opaque`" else
    ((o.refused.lookup f).map (·.2) <|> (o.stays.lookup f).map (·.1)).getD "the use is in a term that the replacement does not reach"
  (if l.isEmpty then #[] else
    #[s!"compiled from the Lean definition and not from the `@[implemented_by]` target, since no theorem says that the two are equal: \
      {showSome (l.map fun (f, g) => s!"`{f}` (target `{g}`)")}. The program can be slower than in Lean"]) ++
  (if proved.isEmpty then #[] else
    #[s!"compiled from the Lean definition and not from the `@[implemented_by]` target, although a theorem says that the two are equal: \
      {showSome (proved.map fun (f, g) => s!"`{f}` (target `{g}`; {why f g})")}. The program can be slower than in Lean"])

/-- The warning for `Compiled.unproved`. -/
def unprovedWarning (l : List (Name × Name)) : Array String :=
  if l.isEmpty then #[] else
    #[s!"compiled from the `@[implemented_by]` target, as Lean does, although no theorem says that it is equal to the Lean definition: \
      {showSome (l.map fun (f, g) => s!"`{f}` (target `{g}`)")}. The result can differ from the value in Lean's logic"]

/-- The functions that the program of `o` calls and whose `@[csimp]` theorem is not used (`Repl.notTaken`): the function, the target and the reason. `L` is
its λ□ program. -/
def skippedCsimp (env : Environment) (o : RCBDriver.Source) (L : GlobalDeclarations × LBTerm) : List (Name × Name × String) :=
  let used : Std.HashSet Kername := .ofList ((RCBDriver.tidy L.1 L.2).map (·.1))
  let isExtern := (RCBDriver.natExternView (EnvView.ofEnvironment env)).isExtern
  o.src.names.filterMap fun f => if used.contains (toKername f) && !isExtern f then Middle.Inline.Hyd.Repl.notTaken env isExtern f |>.map (f, ·) else none

/-- The axioms that the program of the theorem declares, without the texts of messages. -/
def axiomsOf (o : RCBDriver.Source) : List Name :=
  let s := o.user
  s.names.filter fun n => !Middle.Inline.Hyd.Prep.isMessage n && ((s.view.find? n).any (· matches .axiomInfo _))

/-- What the command says of the functions that compute by unfolding (option `unfold`): what the theorem says of the user's own term, and that it says
nothing where the recursion is deeper. A function that returns a function is named: its recursion may go on inside the function that it returns, and
such a call is not equal to its body by any number of unfoldings. -/
def unfoldLines (c : Config) (o : RCBDriver.Source) : CoreM (List String) := do
  if o.unfolded.isEmpty then
    return match o.folded with
      | some w => [s!"The option `unfold` does not apply: {w.replace "\n" " "}"]
      | none => []
  let funs ← o.unfolded.filterM fun f => do
    let some (.defnInfo d) := o.user.view.find? (Compiler.mkUnsafeRecName (f.str "_hydropus_new")) | return false
    -- the heartbeats that the checks have used are not those of this question
    try withCurrHeartbeats <|
      (Meta.forallBoundedTelescope d.type (some (Middle.Feat.Rec.WFCheck.lamCount d.value)) fun _ T => return (← Meta.whnf T).isForall).run'
    catch _ => return false
  return [s!"Lean's kernel does not compute {showDefs o.unfolded} (the recursion is not on a measure in Nat, or it is a partial_fixpoint). In the program of \
      the theorem such a function computes by {c.unfold} unfoldings of its equation (option `unfold`), and `replCheckD` checks the proof that the number of \
      the program is that of your own term. If the program calls it with a deeper recursion, the program has no value in the semantics of the theorem, and \
      the theorem says nothing about it."] ++
    if funs.isEmpty then [] else [s!"{showDefs funs} returns a function. If the recursion goes on inside the function that it returns, the call has no \
      value in the theorem, for any number of unfoldings, and the theorem says nothing about the program."]

/-- The equations `f.eq_def` of the functions that compute by unfolding: the proof about the main term rests on them. -/
def unfoldEquations (o : RCBDriver.Source) : CoreM (List Name) :=
  withCurrHeartbeats <| o.unfolded.filterMapM fun f => (Middle.FrontProg.EqDef.eqDefName? f).run'

/-- The lines of `validate` about replacements, and about the axioms of the proof of the equation. -/
def replLines (o : RCBDriver.Source) : List String :=
  (if o.replaced.isEmpty then [] else [s!"Replaced, by a theorem that the two functions are equal: \
    {showSome (o.replaced.map fun (f, g) => s!"`{f}` by `{g}`")}. `replCheckD` checks the proof that the program computes the same number."]) ++
  (if o.axioms.contains ``funext then ["The proof uses `funext`, which is an axiom in the program of the theorem: its proof in Lean needs \
    quotient types."] else []) ++
  (if o.assumed.isEmpty then [] else [s!"In the program of the theorem these are {assumedText}: {showSome (o.assumptions.map (·.show)) 100}."]) ++
  (if o.userAxioms.isEmpty then [] else [s!"The proof that the program computes the same number depends on the axioms of the user's program \
    {showSome (o.userAxioms.map (s!"`{·}`")) 100}. If they contradict each other, it says nothing."]) ++
  (if o.repl.isNone && o.assumed.isEmpty then [] else [s!"All axioms in the program of the theorem: {", ".intercalate ((axiomsOf o).map (s!"`{·}`"))}."])

/-- **The computed premises about the main term of a program with input and output** (the fields `uses` and `driver` of
`KernelRight`), beside `checksB`: the form of the user's term, and `plainB` of the prepared one. The last line is no premise by itself: with
replacements `checksB` asks for an equation of two numbers, and the main term is none, so `checksB` is false. -/
def ioChecks (c : Config) (o : RCBDriver.Source) : List Check :=
  if c.io == .none then List.nil else
  let form : Check := if c.io == .function then
      ⟨"isFunB", Hydropus.IO.isFunB o.user, "the main term is no constant of the declared type `Nat → Nat`: name the term by a definition"⟩
    else ⟨"kitOf", (Hydropus.IO.kitOf o.user).isSome, "the main term is not `Hydropus.IO.kit t`"⟩
  let plain : Check :=
    ⟨"plainB", Hydropus.IO.plainB o.src, "the main term is a constructor, a `casesOn` or a recursor: name the term by a definition"⟩
  let repls : Check :=
    ⟨"replCheckD", o.repl.isNone, "functions are replaced by equal ones, and for a program with input the equation is not checked. The options `checked` \
      and `replace := false` compile the program without the replacements"⟩
  List.cons form (List.cons plain (List.cons repls List.nil))

/-- The theorem of the kernel front for the source `o`, and what it leaves open. -/
def theoremOf (c : Config) (o : RCBDriver.Source) : String × String :=
  match c.io with
  | .function => (kernelThm "uses", "SrcNum: the program has a value at the argument, a number")
  | .program => (kernelThm "driver", "SrcNum: the numbers of the operations and of the result, for each list of responses")
  | .data => (kernelThm "driver", "Computes (SrcNum p') a r: the program at the arguments `a` ends with `r`, for each call")
  | .none => (kernelThm ("value" ++ (if o.repl.isSome then ", replaced" else "") ++ if o.words.isEmpty then "" else ", names"),
    "LeanMN.Eval: the program has a value, a number")

/-- The answer of `validate` for a source and its checks (`sourceChecked`): which theorem applies, or which check fails and at which construct.
`verdict` says what Lean's kernel has checked (`RCBDriver.Proofs.Report.verdict`), and `ds` and `out` are the λpure program of the source and its output. -/
def validate (c : Config) (verdict : String) (ds : Except Refusal (Array (Decl .impure))) (out : Except Refusal Output) :
    RCBDriver.Source × List Check → CoreM Answer := fun (o, cs) => do
  let s := o.src
  let r ← validOK c out
  let cs := cs ++ ioChecks c o
  let (thm, opens) := theoremOf c o
  let line := premiseLine
  let env ← getEnv
  let box? := EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e
  let skipped := match box? with
    | .ok L => if c.replace then skippedCsimp env o L else []
    | .error _ => []
  let why {ε α : Type} [ToString ε] : Except ε α → String
    | .ok _ => ""
    | .error e => toString e
  -- the premise of the field `names`;`RCBDriver.wordStep` makes the source only where it holds
  let names := match o.own? with
    | some s => Middle.Word.wordB o.words s
    | none => true
  -- the line says `holds` only for a value of an evaluator with a soundness theorem
  let isValue (k : Check) : Bool := k.holds && (k.name == valueName || k.name == valueTested || k.name == valueOpen)
  let valueLines := match cs.find? isValue with
    | some k =>
      if k.name == valueName then [s!"holds  {valueName}: {k.detail}"] else
      if k.name == valueTested then [s!"tested, not proved  {valueName}: {k.detail}"] else s!"not computed  {opens}" :: (k.detail.splitOn "\n").filter (· ≠ "")
    | none => if cs.any (·.name == valueName) then [] else [s!"not computed  {opens}"]
  let lines := (cs.filter (!isValue ·)).map (fun k => line k.holds k.name k.detail) ++
    (if cs.any (fun k => k.name == "prepCheckD" || k.name == "replCheckD") then [] else
      ["not computed  prepCheckD: the typed environment, since another check fails"]) ++
    (if o.words.isEmpty then [] else [line names "wordB" "the new names of the operations on machine words"]) ++
    [line ds.toBool (if o.words.isEmpty then "compileK4E 3 gives a program" else "compileKS 3 gives a program") (why ds)] ++
    (if ds.toBool then [line r.toBool (match r with | .ok (o, _) => textLine o | .error _ => "the code generator gives a text") (why r)] else []) ++
    valueLines ++
    [s!"The theorems of the program: {verdict}"] ++
    (if o.panics.isEmpty then [] else [s!"A panic is `default` in {showDefs o.panics}; `prepCheckD` compares \
      each changed definition with the old one."]) ++
    (if o.words.isEmpty then [] else [s!"The operations on machine words have their Lean definitions: {showDefs o.words}."]) ++
    replLines o ++ (← unfoldLines c o) ++
    (if o.unreplaced then ["The theorem applies only without the replacements. The options `checked` and `replace := false` compile this program, \
      which can be slower; without them the program with the replacements may be compiled."] else []) ++
    (if o.stays.isEmpty then [] else [s!"Not replaced everywhere: {showSome (o.stays.map fun (d, w, _) => s!"in `{d}`, {w}")}."]) ++
    (let l := o.refused ++ skipped
     if l.isEmpty then [] else [s!"Not replaced, although a theorem says that the two are equal: \
      {showSome (l.map fun (f, g, w) => s!"`{f}` by `{g}` ({w})") 20}."]) ++
    (let axioms := o.axioms.filter fun n => n != ``funext && !o.assumed.any (·.isPrefixOf n)
     if axioms.isEmpty then [] else [s!"In the user's program of the theorem the constants that only messages of panics and scripts of \
      default proofs mention are axioms: {showSome (axioms.map showDefShort)}."]) ++
    sizeLines c.route.box s ds.toOption ++ ((r.toOption.map (mlirLine ·.2)).getD .nil) ++ (r.toOption.map (conclusionLine ·.1 c.io)).toList
  let table := "\n".intercalate lines
  let warnings := match box? with
    | .ok L => logicalWarning env o (logicalDefs env s L)
    | .error _ => #[]
  if cs.all (·.holds) && names && r.toBool then
    return { out := s!"The correctness theorem applies ({thm}).\n{table}", warnings }
  else return { error? := some (s!"The correctness theorem does not apply.\n{table}", 1), warnings }

/-- The result of `x` with the limit of the option `timeLimit`, or an error that names the check `what`. The test for a value has its own time besides (`valueWithin`). -/
def limited {α : Type} (c : Config) (what : String) (x : MetaM (Except String α)) : CoreM (Except String α) := do
  return (← within (c.timeLimit + valueSeconds c) x.run').getD (.error (limitMessage c.timeLimit what))

/-- `nestedReport` with the limit of the option `timeLimit`. -/
def nestedWithin (c : Config) (s : Middle.FrontProg.Closed.FrontSrc) (always : Bool) : CoreM (Except String (List Check × ValueTest)) :=
  limited c "the check of the translated program" (nestedReport c.envFuel s always)

/-- `Compiled.hypotheses` with the limit of the option `timeLimit`. -/
def hypothesesWithin {c : Config} (p : Compiled c) (e : Lean.Expr) : CoreM (Except String Compiled.Covered) :=
  limited c "the check of the hypotheses" (p.hypotheses e)

/-- What a program that the front of `compile_correct` refuses is compiled without: `compile_correct_nested` has no step for replacements, unfoldings and
machine words. `o` is the source of `sourceOf`, which the front refuses, with its replacements in `refused`, and `L` is the λ□ program. `nested` says that
the program has nested types; else no theorem speaks about it at all. -/
def withoutSteps (env : Environment) (o : RCBDriver.Source) (L : GlobalDeclarations × LBTerm) (nested : Bool) : List String :=
  let what := if nested then "a program with nested types" else "a program without a correctness theorem"
  let why := if nested then "no theorem covers the two together" else "no theorem covers the program"
  (if o.refused.isEmpty then [] else [s!"{what.capitalize} is compiled without replacements by equal functions, since {why}: \
    {showSome (o.refused.map fun (f, g, _) => s!"`{f}` stays, not `{g}`")}. The program can be slower."]) ++
  (if o.folded.isNone then [] else [s!"The program has a recursion that Lean's kernel does not compute. The option `unfold` does not apply to {what}: \
    {why}."]) ++
  (let absent : Std.HashSet Kername := .ofList (RCBDriver.missing (RCBDriver.tidy L.1 L.2))
   let words := o.src.names.filter fun n => absent.contains (toKername n) && RCBDriver.natOpName n && !RCBDriver.hasCode n && !RCBDriver.onNat env n
   if words.isEmpty then [] else [s!"No theorem covers machine words together with {if nested then "nested types" else "such a program"}, and the compiler \
     has no code for them here: \
     {showSome (words.map fun n => s!"`{n}`")}."])

/-- The lines about sizes for a program with nested types: `L` is its λ□ program, and `ds` the λpure program of `lboxToPure box L`. They are those of `sizeLinesC`,
and before them the bounds on the λ□ program that pass B gets, which this route checks. -/
def sizeLinesN (box : Middle.Red.BoxOpts) (L : GlobalDeclarations × LBTerm) (ds : Option (Array (Decl .impure))) : List String :=
  let q? := Middle.Red.boxRun box rounds (Middle.Unrec.unrecProg rounds (Middle.EtaOps.etaOps L))
  boundLines ((q?.map fun q => Middle.Inline.Accept.boxBounds q.1 q.2).getD List.nil ++ sizeLines.pureBoundsOf ds) ++ (ds.map tagLine).getD List.nil

/-- The answer of `validate` for a program that the front of `compile_correct` refuses. With nested types: the hypotheses of
`Hydropus.kernel_correct` (`.nested`), or the one that fails. Without: the reason of the refusal. `o` is as in `withoutSteps`, and `verdict` as in
`validate`. -/
def validateNested {c : Config} (p : Compiled c) (verdict : String) (o : RCBDriver.Source) (s : Middle.FrontProg.Closed.FrontSrc) : CoreM Answer := do
  let nested := !(p.nestedTypes s).isEmpty
  if !nested then
    let env ← getEnv
    return { error? := some ("\n".intercalate (s!"The correctness theorem does not apply: {p.refusal}." ::
        s!"The program is compiled, by the same eraser, but no theorem speaks about it. The theorems of the program: {verdict}" ::
        withoutSteps env o p.box false), 1), warnings := logicalWarning env o (logicalDefs env s p.box) }
  let types := showDefs (Middle.NestFront.nestedTypes s)
  let env ← getEnv
  let warnings := logicalWarning env o (logicalDefs env s p.box)
  let notes := [s!"The theorems of the program: {verdict}"] ++
    (if o.panics.isEmpty then [] else [s!"A panic is `default` in {showDefs o.panics}; Lean's kernel accepts each changed definition as equal to the old \
      one, and the theorem is about the program after this change."]) ++ withoutSteps env o p.box true
  let no (table : List String) (sizes : List String := List.nil) : Answer :=
    { error? := some ("\n".intercalate (s!"The correctness theorem does not apply. The program has the nested inductive types {types}." :: table ++ notes ++
        sizes), 1), warnings }
  match ← nestedWithin c s false with
  | .error w => return no [s!"FAILS  the translation to a program without nested types: {w}"]
  | .ok (cs, v) =>
    let (ds, r) := (p.pure.get, ← validOK c p.out.get)
    let why {ε α : Type} [ToString ε] : Except ε α → String
      | .ok _ => ""
      | .error e => toString e
    let table := cs.map (fun k => premiseLine k.holds k.name k.detail) ++ [premiseLine ds.toBool "nestedPure gives a program" (why ds)] ++
      (if ds.toBool then [premiseLine r.toBool (match r with | .ok (o, _) => textLine o | .error _ => "the code generator gives a text") (why r)] else []) ++
      (match v with
        | .proved _ => (v.lines "SrcEvalMA").map (· ++ ". A function by well-founded recursion is checked for the calls of this run.")
        | v => v.lines "SrcEvalMA") ++
      (if cs.all (·.holds) then eqnsLine (Middle.NestFront.eqnNames s) else [])
    let sizes := sizeLinesN c.route.box p.box ds.toOption
    if let (true, .ok (out, a)) := (cs.all (·.holds) && !(v matches .fails _), r) then
      return { out := "\n".intercalate (s!"The correctness theorem for programs with nested types applies ({``Hydropus.kernel_correct}; the nested \
        types are {types})." :: table ++ notes ++ sizes ++ mlirLine a ++ [conclusionLine out]), warnings }
    else return no table sizes

/-- What a user should know about the theorem at a program that the command compiles to `act`. For the kernel front this is a warning for
the actions that write or run code, unless the option `checked` computes the premises. The two cheap premises are computed (`frontChecks`);
the typed environment is not, since it may take many seconds. -/
def scope {c : Config} (p : Compiled c) (act : Action) : Array String :=
  match c.front with
  | .kernel => match act, c.checked, p.source? with
    | .mlir _, false, some o | .llvm _, false, some o | .exe _, false, some o | .run, false, some o =>
      match (frontChecks o.src ++ quickValue c o).find? (!·.holds) with
      | some k => #[s!"the correctness theorem does not apply to this program: {k.name}: {k.detail}"]
      | none => #["it was not computed whether the correctness theorem applies to this program: the check of the typed environment \
          (`prepCheckD`) was not run (`#hydropus validate`, or the option `checked`)" ++ if p.words.isEmpty then "" else
          ". The program has machine words, and this check often refuses theorems of Lean's library that their definitions use"]
    | _, true, some o =>
      (if o.assumed.isEmpty then #[] else
        #[s!"in the program of the correctness theorem these are {assumedText}: {showSome (o.assumptions.map (·.show)) 100}"]) ++
      (if o.userAxioms.isEmpty then #[] else
        #[s!"the correctness theorem depends on the axioms of the program {showSome (o.userAxioms.map (s!"`{·}`")) 100}"])
    | .mlir _, false, none | .llvm _, false, none | .exe _, false, none | .run, false, none => match p.nested? with
      | some s =>
        if (p.nestedTypes s).isEmpty then #[s!"no correctness theorem covers this program: {p.refusal}"] else
        #[s!"it was not computed whether the correctness theorem for programs with nested types ({showDefs (Middle.NestFront.nestedTypes s)}) \
          applies to this program (`#hydropus validate`, or the option `checked`)"]
      | none => #[]
    | _, _, _ => #[]
  | .compiler => match p.lcnf with
    | .error w => #[s!"no theorem covers this program with `front := .compiler`: {lcnfWhy w}"]
    | .ok _ => if c.checked then #[] else
      #["the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)"]

/-- The theorems of the replacements in the source `o`: that of `@[hydropus_impl]`, else that of `@[csimp]`, as `Repl.equationOf` chooses. -/
def replTheorems (env : Environment) (o : RCBDriver.Source) : List Name :=
  o.replaced.filterMap fun (f, _) =>
    let impl := Middle.Inline.Hyd.Repl.implEqName f
    if env.contains impl then some impl else ((Lean.Compiler.CSimp.ext.getState env).map.find? f).map (·.thmName)

/-- What an executable with input and output says about the theorems. The check of the typed environment runs with the option `checked` only. `strong?` is what
the search for the stronger theorem gave (`provedOf`): its name, or why it does not apply. -/
def ioScope (c : Config) (o : RCBDriver.Source) (strong? : Option (Except String String)) : Array String :=
  let thm := (theoremOf c o).1
  let driver (thm : String) := s!"the correctness theorem for this executable (`{thm}`) is about the calls that the driver makes; the driver itself, in C \
    (`runtime/hydropus_io.c`), is outside the theorem"
  if let some (.ok thm) := strong? then #[driver thm] else
  let driver := driver thm ++ match strong? with
    | some (.error w) => s!". The stronger theorem for such programs does not apply: {w}"
    | _ => ""
  match (ioChecks c o ++ frontChecks o.src ++ quickValue c o).find? (!·.holds) with
  | some k => #[s!"the correctness theorem `{thm}` does not apply to this program: {k.name}: {k.detail}"]
  | none => if c.checked then #[driver] ++ (if o.assumed.isEmpty then #[] else
        #[s!"in the program of the correctness theorem these are {assumedText}: {showSome (o.assumptions.map (·.show)) 100}"]) else
    #[driver, "it was not computed whether the correctness theorem applies to this program: the check of the typed environment \
      (`prepCheckD`) was not run (the option `checked`)"]

/-- The type of the compiled term: that of `Hydropus.IO.kit t` for a program with input and output (`inputOf`). -/
def compiledType (c : Config) : Lean.Expr :=
  let nat := mkConst ``Nat
  match c.io with
  | .none => nat
  | .function => .forallE `n nat nat .default
  | .program | .data => .forallE `i nat (.app (mkConst ``Hydropus.IO.Kit) (.bvar 0)) .default

/-- What the term rests on, with lines about the replacements in its code. For the front `.compiler` the `@[csimp]` theorems belong to it, also
those that are not active any more: the compiler uses their equations, and no term mentions them. The eraser (`.erase`) reads the constants
`f._unsafe_rec` only. For the kernel front see `replTheorems`. `unprovedWarning` names the targets of `@[implemented_by]`, so the lines here are those of
the functions `f` for which the kernel does not see that `f._unsafe_rec` satisfies the equation of `f` (`recClaim`). -/
def proofsOf (c : Config) (e : Lean.Expr) (act : Action) : CoreM (RCBDriver.Proofs.Report × Array String) := do
  let env ← getEnv
  let r ← RCBDriver.Proofs.report env List.nil (some (e, compiledType c))
  let erase := act matches .erase _
  if c.front == .kernel && !erase then return (r, #[])
  let prep := if c.panicAsDefault && !erase then RCBDriver.panicToDefault r.search.L.find? else id
  let (r, lines) ← (r.withReplaced (!erase) e prep).run'
  return (r, (lines.filter (!·.startsWith "the compiled code uses")).toArray)

/-- A search with a time limit of its own (`Deadline`), which it reads between its steps. A step that began before the limit gets as much time again, and at least 5
seconds: the last step, `accept`, is long, and a program is not lost because this step ends after the limit. The search names the declaration where it stops, so its
own limit comes first. -/
def searchWithin {α : Type} (seconds : Nat) (x : IO α) : CoreM (Except String α) := do
  let most := seconds + max 5 seconds
  return match ← within most (x : CoreM α) with
    | some a => .ok a
    | none => .error (limitMessage most "a step of the search for the premises")

/-- **The compiler with the theorem that has no open premise** (`Hydropus.class_correct`) for the term `e` with the source `o`. The theorem has no step
for replacements and unfoldings, and it reads the unfolding equations in the view of the source. So the source is made again: without replacements and
unfoldings, and after `modelDecls`. The result has the source that is compiled. -/
def guaranteedOf (c : Config) (e : Lean.Expr) (o : RCBDriver.Source) (seconds : Nat := c.timeLimit) : MetaM (Except Refusal (RCBDriver.Source × Found c)) := do
  discard <| modelDecls o.src
  let o ← withCurrHeartbeats <| sourceOf { c with replace := false, unfold := 0 } e
  let base ← modelDecls o.src
  let r := (← searchWithin seconds (guaranteed c seconds base e o.src)).mapError (⟨"theorem", ·⟩) |>.bind id
  return do
    let g ← r
    discard <| modelOK g.p.o
    return (o, g)

/-- The lines of `validate` about `g`, the result for `o`. `old` is the answer about `Hydropus.kernel_correct`, and `a` is the code of `g`, which the command accepts. -/
def guaranteedLines (verdict : String) (old : Answer) (o : RCBDriver.Source) {c : Config} (g : Found c) (a : Accepted c .exe) : Answer :=
  let which := match g.how with
    | .own | .model => "It is about the constant in Lean's own declarations."
    | .prepared => "It is about the main term and the values of the prepared program."
  { old with
    error? := none
    out := "\n".intercalate ([s!"The correctness theorem applies ({classThm "a number"}).", premiseLine true "the program is in the class (accept, boxRB)" "",
      premiseLine true "compileK4E 3 gives a program" "", premiseLine true (textLine g.p.o) "",
      s!"{which} No premise is left open: the program has a value, and the module returns it. It uses the axiom Cardinal.exists_inaccessibles."] ++
      (readingLine g.changed).toList ++ [s!"The theorems of the program: {verdict}"] ++
      (if o.panics.isEmpty then [] else [s!"A panic is `default` in {showDefs o.panics}."]) ++
      (match old.error? with
        | some (w, _) => [if c.guarantee then "The program is compiled without replacements and unfoldings; the option `guarantee` makes this program."
              else "The program with the option `guarantee` has the same text as the one that `run` compiles.",
            s!"About the theorem for the default options: {w}"]
        | none => []) ++ sizeLines c.route.box o.src (some g.p.o.pure) ++ mlirLine a ++ [conclusionLine g.p.o]) }

/-- **The premises on a program with arguments, or with input and output, for the theorem that asks no evaluation of the source** (`Hydropus/Entry/Proved.lean`), for
the term `e` with the source `o`. The program is that of the command without `checked`, also with its replacements. The class reads the unfolding equations in the
view of the source, so the source is made again after they are in the environment (as in `guaranteedOf`). The last part are the declarations that the theorem reads in
another form (`accReading`). -/
def provedOf (c : Config) (e : Lean.Expr) (o : RCBDriver.Source) (seconds : Nat := c.timeLimit) : MetaM (Except String (RCBDriver.Source × Entry.Proved c × List Name)) := do
  discard <| modelDecls o.src
  let o ← withCurrHeartbeats <| sourceQuick c e
  let base := EnvView.ofEnvironment (o.replEnv.getD (← getEnv))
  let (e₀, pf) := match o.repl with
    | some (e₀, pf) => (e₀, some pf)
    | none => (o.src.e, none)
  return ((← searchWithin seconds (Entry.prove c seconds base e₀ pf o.src)).bind id).map (o, ·)

/-- The theorem of `provedOf`. -/
def provedThm : String := classThm "input and output"

/-- The answer of `validate` where the theorem of `provedOf` applies. `a` is the code of `p`, which the command accepts. -/
def provedLines (c : Config) (verdict : String) (old : Answer) (o : RCBDriver.Source) (p : Entry.Proved c) (changed : List Name) (a : Accepted c .exe) : Answer :=
  let line (n : String) := premiseLine true n ""
  { old with
    error? := none
    out := "\n".intercalate ([s!"The correctness theorem applies ({provedThm}).", line "boxB", line "InKit", line "runEqB",
        line "compileK4E 3 gives a program", line (textLine p.o)] ++
      (if c.io == .data then [line "lawOf: for all arguments the program reads the values that were written, and writes the result (a theorem in Lean)"] else []) ++
      [s!"not computed  ProvesRun, for each {if c.io == .data then "call" else "run"}: the declarations of the theorem prove its result for the program as it was \
          written, as one equation (Hydropus.IO.run). {if c.io == .data then "In Lean it follows from the law, for all arguments (Hydropus.Entry.runCall)."
            else "In Lean it is Hydropus.IO.run_kit."}",
        "The theorem has the premise of a tower of inaccessible cardinals. It asks for no evaluation of the source."] ++ (readingLine changed).toList ++
      [s!"The theorems of the program: {verdict}"] ++
      (if o.panics.isEmpty then [] else [s!"A panic is `default` in {showDefs o.panics}."]) ++
      (if o.replaced.isEmpty then [] else [s!"Replaced, by a theorem that the two functions are equal: \
        {showSome (o.replaced.map fun (f, g) => s!"`{f}` by `{g}`")}. The environment has the proof (ReplKit)."]) ++
      sizeLines c.route.box o.src (some p.o.pure) ++ mlirLine a ++ [conclusionLine p.o c.io]) }

/-- The refusal of a program that no theorem without an open premise covers, by every command with the option `guarantee`. -/
def notGuaranteed (why : String) : Refusal := ⟨"no theorem without an open premise covers the program (option `guarantee`)", why⟩

/-- A theorem that says more than the one of `validate`, and costs more. -/
structure Stronger where
  /-- Its names. -/
  names : String
  /-- What it says more. -/
  gain : String
  /-- The option that asks for it, and whether it is set. -/
  option : String
  asked : Bool
  /-- With the option a program that it does not cover is refused. -/
  only : Bool
  /-- The answer if it applies, with the output that the theorem is about, or the reason why it does not. -/
  find : MetaM (Except String (Answer × Output))

/-- The answer `a` of `validate` for a program to which `run` gives the answer `refused?`: first that one, in the same words, then what `a` says. -/
def refusedAnswer (a : Answer) : Option Failure → Answer
  | none => a
  | some f => { a with out := "", error? := some (s!"The correctness theorem says nothing about this program. {f}\n{match a.error? with | some (w, _) => w | none => a.out}", f.code) }

/-- The answer of `validate` where a theorem applies to another program than the one that `run` compiles with the same options: a refusal that names the option with which the command compiles
that program. `thm` is the theorem, and `a` is the answer so far. -/
def otherProgram (option thm : String) (a : Answer) : Answer :=
  { a with out := "", error? := some (s!"The correctness theorem does not apply to the program that `run` compiles with these options.\n\
      With the option `{option}` the command compiles a program to which a theorem applies ({thm}).\n{match a.error? with | some (w, _) => w | none => a.out}", 1) }

/-- **The rule for what `validate` prints**, for numbers, functions, and programs with input and output. `a` is the answer about the cheaper theorem. If the option
asks for the stronger one, or if the cheaper one does not apply, the stronger one is tried. The answer names the strongest theorem that was found to apply, with what it leaves
open. If another one was tried it says why that one does not apply, and if none applies it has the reasons of both.

`refused?` is the answer of `run` to the program if `run` refuses it. Then no theorem is named, unless the option asks for the stronger one: with it `run` takes the program of that
theorem, and `Stronger.find` asks whether that one is accepted.

`text?` is the text of the program that `run` compiles with the same options. Without the option the stronger theorem can be about another program, as one without replacements. Then no theorem
was found for what `run` compiles, and the answer is a refusal that names the option. -/
def strongest (a : Answer) (refused? : Option Failure) (text? : Option String) (t : Stronger) : CoreM Answer := do
  let a := refusedAnswer a refused?
  if refused?.isSome && !t.asked then return a
  if a.error?.isNone && !t.asked then
    return { a with out := s!"{a.out}\nNot tried: {t.names}, {t.gain} (option `{t.option}`)." }
  match ← t.find.run' with
  | .ok (b, o) =>
    if t.asked || text? == some o.text then return b
    return otherProgram t.option t.names a
  | .error r => match a.error? with
    | some (w, n) =>
      if t.asked && t.only then return { a with error? := some (s!"{Failure.refused (notGuaranteed r)}\n{w}", n) }
      return { a with error? := some (s!"{w}\nThe stronger theorem does not apply either ({t.names}): {r}", n) }
    | none =>
      if t.only then return { a with out := "", error? := some (s!"{Failure.refused (notGuaranteed r)}\n{a.out}", 1) }
      return { a with out := s!"{a.out}\nThe stronger theorem does not apply ({t.names}): {r}" }

/-- The seconds for the stronger theorem: `timeLimit` if the option asks for it (`asked`), else at most 30, since `validate` tries it by itself. -/
def secondsFor (c : Config) (asked : Bool) : Nat := if asked then c.timeLimit else min c.timeLimit 30

/-- The answer of `validate` for the kernel front. `a` is the answer of `validate` for the source `o`, and `refused?` and `text?` are as in `strongest`. `tried?` says why the theorem of
`provedOf` does not apply, if it was tried before. -/
def validateMore (c : Config) (verdict : String) (e : Lean.Expr) (o : RCBDriver.Source) (a : Answer) (refused? : Option Failure) (text? tried? : Option String) : CoreM Answer :=
  match c.io with
  | .none => strongest a refused? text? {
      names := classThm "a number", gain := "which proves also that the program has a value"
      option := "guarantee", asked := c.guarantee, only := true
      find := do match ← guaranteedOf c e o (secondsFor c c.guarantee) with
        | .error r => return .error (toString r)
        | .ok (o, g) => return (← (acceptOutput c .exe g.p.o).run).mapError toString |>.map (guaranteedLines verdict a o g ·, g.p.o) }
  | .function => return refusedAnswer a refused? -- no theorem without the evaluation is known for this mode
  | .data | .program => strongest a refused? text? {
      names := provedThm, gain := "which asks for a proof in Lean's logic of the result of a call, and not for an evaluation of the source"
      option := "checked", asked := c.checked, only := false
      find := do
        if let some w := tried? then return .error w
        match ← provedOf c e o (secondsFor c c.checked) with
        | .error w => return .error w
        | .ok (o, p, changed) => return (← (acceptOutput c .exe p.o).run).mapError toString |>.map (provedLines c verdict a o p changed ·, p.o) }

/-- The output for the option `guarantee`: that of the theorem without an open premise, for the source `o`, or for a program `s` with nested types that of
`kernel_correct` with a computed value (`nestedReport`). -/
def guaranteedOutput {c : Config} (p : Compiled c) (e : Lean.Expr) (o? : Option RCBDriver.Source) : CoreM (Except Refusal Output) := do
  let no (w : String) : Except Refusal Output := .error (notGuaranteed w)
  match p.nested?, o? with
  | some s, _ =>
    if (p.nestedTypes s).isEmpty then return no p.refusal -- no theorem speaks about the program at all
    match ← nestedWithin c s true with
    | .error w => return no s!"the translation to a program without nested types: {w}"
    | .ok (cs, v) => match cs.find? (!·.holds), v with
      | some k, _ => return no s!"{k.name}: {k.detail}"
      | none, .proved _ => return p.out.get
      | none, .fails why => return no s!"SrcEvalMA: {why}"
      | none, _ => return no "SrcEvalMA: the evaluator gives no value for the program within its limit"
  | none, some o => match ← (guaranteedOf c e o).run' with
    | .ok (_, g) => return .ok g.p.o
    | .error r => return no (toString r)
  | none, none => return no "no source"

/-! ## Programs with primitive types

A program with arrays, byte arrays, strings, or another type of the list `prims` (`Middle/Inline/Arr/Find.lean`) goes another way from λ□ to the text, in which the
operations on these types are linked to builtins of the run-time system (`ArrayKernel.lean`, `Array.lean`). The command sees by itself which way a program goes. -/

/-- The warning for functions that keep Lean's definition although a theorem allows a faster one. The program is right, but it can take a number of steps like
a number that it computes with, as `Nat.log2` by its definition does. Nothing for a source without its replacements, which has a warning of its own, or with the
option `replace := false`. `L` is the λ□ program, for the theorems that the search did not take. -/
def slowerWarning (c : Config) (env : Environment) (o : RCBDriver.Source) (L : GlobalDeclarations × LBTerm) : Array String :=
  if o.unreplaced || !c.replace then #[] else
  let l := slower env o (skippedCsimp env o L)
  if l.isEmpty then #[] else
    #[s!"functions keep Lean's definition although a theorem says that a faster one is equal, so the program can take many more steps than in Lean: {showSome l}"]

/-- A text of this way, from either front. -/
structure PrimOut where
  text : String
  module : PureVeir.Compiler.MModule
  /-- The program in λ□, or why there is none. -/
  box : Except String (GlobalDeclarations × LBTerm)
  pure : Array (Decl .impure)
  /-- The λpure program of the front, before the passes. -/
  front : Middle.Inline.Arr.ArrProg
  /-- The source, for the front `.kernel`. -/
  source? : Option RCBDriver.Source := none
  trace : Array String
  /-- The computed premises of the theorem: the lines of `validate`, also if one fails. -/
  premises : MetaM (Except String (List String))

/-- The program with the source `o` of the front `.kernel`, if it has primitive types. -/
def primOfKernel (c : Config) (e : Lean.Expr) (o : RCBDriver.Source) : CoreM (Option (Except Refusal PrimOut)) := do
  match ← (primRoute c e o).run' with
  | none => return none
  | some (.error m) => return some (.error ⟨"primitive types", m⟩)
  | some (.ok ⟨s, t⟩) => return some <| .ok {
      text := t.text, module := t.module, pure := t.prog.ds, front := t.front, source? := some s
      box := (Middle.Inline.Arr.boxP s.src).mapError (·.describe)
      trace := (sourceTrace s).push "route=primitive types" |>.push t.trace
      premises := do
        let (good, lines) ← validatePrims c e (some t.text) (some s)
        return if good then .ok lines else .error ("\n".intercalate lines) }

/-- The definition `f` with the front `.compiler`, if Lean's compiler has no code for a function that it calls. -/
def primOfCompiler (c : Config) (f : Name) : CoreM (Option (Except Refusal PrimOut)) := do
  match ← (try arrayRoute c f catch ex => return some (.error (← ex.toMessageData.toString))) with
  | none => return none
  | some (.error m) => return some (.error ⟨"primitive types", m⟩)
  | some (.ok o) => return some <| .ok {
      text := o.text, module := o.module, pure := o.prog.ds, front := o.src
      box := match FromLCNF.eraseLcnfPure (Middle.Inline.Arr.arrCtx o.env o.comps) Middle.Inline.Arr.cfgP .base o.comps f with
        | .ok (.untyped lenv (some main), _) => .ok (lenv, main)
        | .ok _ => .error "no main term"
        | .error err => .error (LcnfProof.Checked.errStr err)
      trace := #["route=primitive types", o.out.trace]
      premises := return o.lines }

/-- The answer of `validate` for a program with primitive types. `code` is its code. -/
def judgePrims (c : Config) (r : PrimOut) (code : Code) (verdict : String) : CoreM Answer := do
  let more := s!"The theorems of the program: {verdict}" :: sizeLinesC (some r.front.ds)
  match ← (acceptCode c .exe code).run with
  | .error f => return refusedAnswer { error? := some ("\n".intercalate more, 1) } (some f)
  | .ok a => match ← r.premises.run' with
    | .ok lines => return { out := "\n".intercalate (lines ++ more ++ mlirLine a) }
    | .error w => return { error? := some ("\n".intercalate (w :: more), 1) }

/-- **The answer for a program with primitive types**: every action of the command. -/
def answerPrims (c : Config) (r : PrimOut) (act : Action) (proofs : RCBDriver.Proofs.Report) (notes : RCBDriver.Proofs.Report → Array String) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  if c.guarantee then
    return ← refuse (notGuaranteed "it has arrays, byte arrays or strings, and the theorem for these programs leaves open that the program has a value")
  if c.numbers == .small then
    return ← refuse ⟨"option `numbers`", "a program with arrays, byte arrays or strings needs the module with its own number functions (`numbers := .any`)"⟩
  let env ← getEnv
  let proofs ← match r.source? with
    | some s => proofs.more env (s.leanNames ++ replTheorems env s)
    | none => pure proofs
  if let some m := proofs.refusal c.allowSorry then return ← refuse ⟨"proofs", m⟩
  let warnings := notes proofs ++ match r.source?, r.box with
    | some s, .ok L => slowerWarning c env s L
    | _, _ => #[]
  let code : Code := { text := r.text, module? := Thunk.pure (some r.module), kind := fun _ => .number, big := true, io := c.io }
  match act with
  | .validate => return { ← judgePrims c r code proofs.verdict with warnings }
  | .eval => match r.box with
    | .ok p => return { evaluate c p with warnings }
    | .error m => refuse ⟨"front", m⟩
  | .astBox => match r.box with
    | .ok p => return { out := (Serialize.to_sexpr (.untyped p.1 (some p.2) : _root_.Program)).toString, warnings }
    | .error m => refuse ⟨"front", m⟩
  | .astPure =>
    let ts ← r.pure.mapM fun d => return toString (← ppDecl' d .impure)
    return { out := "\n\n".intercalate ts.toList, warnings }
  | _ =>
    let mut warnings := warnings
    if c.checked then
      if let some a := checkedRefusal (← judgePrims c r code proofs.verdict) then return { a with warnings }
    else warnings := warnings.push "it was not computed whether the correctness theorem for programs with arrays, byte arrays and strings applies to this program \
      (`#hydropus validate`, or the option `checked`)"
    withCode c act (acceptCode c act.target code) { warnings, trace := #[s!"config={(repr c).pretty 1000}"] ++ r.trace ++ #[s!"lambdapure_decls={r.pure.size}", s!"mlir_bytes={r.text.utf8ByteSize}",
        s!"premises={if c.checked then "hold" else "not computed"}", s!"proofs_checked={proofs.checked}", "numbers=any"] ++ (← passLinesArr c r.front) }

/-- The lines about sizes for a program with primitive types that this way refuses after its front. `e` is the term, and for the front `.compiler` a constant. -/
def primSizes (c : Config) (e : Lean.Expr) : MetaM (List String) := do
  let front : Except String Middle.Inline.Arr.ArrProg ← if c.front == .kernel then do
      let s ← withCurrHeartbeats <| Middle.Inline.Arr.sourceP e
      pure (match Middle.Inline.Arr.boxP s.src with
        | .ok q => Middle.Inline.Arr.arrOfBoxK q
        | .error _ => .error "")
    else match e.constName? with
      | some f => try
          let (comps, env) ← withoutModifyingEnv do return (← Middle.Inline.Arr.arrComps f, ← getEnv)
          pure (Middle.Inline.Arr.arrFrontOf env comps f)
        catch _ => pure (.error "")
      | none => pure (.error "")
  return match front with
    | .ok p => sizeLinesC (some p.ds)
    | .error _ => .nil

/-- What `validate` finds out about a term with the front `.kernel`. -/
structure Judged where
  /-- The answer of `validate`. -/
  answer : Answer
  /-- The source and the text of the program that the answer is about. With the option `checked` the command compiles this source, and compares the text. -/
  source? : Option RCBDriver.Source := none
  text? : Option String := none
  /-- For input and output with the option `checked`: the theorem of `provedOf`, or why it does not apply. -/
  strong? : Option (Except String String) := none

/-- **The judgement about a term with the front `.kernel`**, for `validate` and for the option `checked`. `first?` is `sourceOf c e` if it is known, `proofs` is the report on
the proofs of the term, and `notes` are the warnings for a report. With input or output and the option `checked` the stronger theorem comes first (`provedOf`): the answer names it
if it applies, and the cheaper one takes long. -/
def judgeKernel (c : Config) (e : Lean.Expr) (first? : Option RCBDriver.Source) (proofs : RCBDriver.Proofs.Report) (notes : RCBDriver.Proofs.Report → Array String) : CoreM Judged := do
  let refuse (r : Refusal) : Judged := { answer := (Failure.refused r).answer }
  let box? (o : RCBDriver.Source) := EraseProof.Machine.NV.frontMDOf o.src.view o.src.cfg o.src.e
  let more (o : RCBDriver.Source) : CoreM (RCBDriver.Proofs.Report × Option String) := do
    let eqs ← unfoldEquations o
    let proofs ← proofs.more (← getEnv) (o.leanNames ++ replTheorems (← getEnv) o ++ eqs)
    return (proofs, proofs.refusal c.allowSorry)
  let mut tried? : Option String := none
  if c.checked && (c.io matches .data | .program) then
    let q ← (sourceQuick c e).run'
    if let .ok _ := box? q then
      match ← (provedOf c e q).run' with
      | .error w => tried? := some w
      | .ok (o, p, changed) =>
        let (proofs, no?) ← more o
        if let some m := no? then return refuse ⟨"proofs", m⟩
        match ← (acceptOutput c .exe p.o).run with
        | .error f => tried? := some (toString f)
        | .ok a =>
          let env ← getEnv
          let warnings := notes proofs ++ match box? o with
            | .ok L => logicalWarning env o (logicalDefs env o.src L)
            | .error _ => #[]
          return { answer := provedLines c proofs.verdict { warnings } o p changed a, source? := some o, text? := some p.o.text, strong? := some (.ok provedThm) }
  let (o, cs) ← (sourceWithin c e first?).run'
  let (proofs, no?) ← more o
  if let some m := no? then return refuse ⟨"proofs", m⟩
  if let .error _ := box? o then
    if let some (.ok p) ← (compileNested c e).run' then
      if let some s := p.nested? then
        let proofs ← proofs.more (← getEnv) (s.names ++ Middle.NestFront.eqnNames s)
        if let some m := proofs.refusal c.allowSorry then return refuse ⟨"proofs", m⟩
        let out ← if c.guarantee then guaranteedOutput p e none else pure p.out.get
        let judged (a : Answer) : Judged := { answer := a, source? := some o, text? := out.toOption.map (·.text) }
        if let some f ← refusedByRun c out then
          return judged { refusedAnswer { error? := some ("\n".intercalate (s!"The theorems of the program: {proofs.verdict}" ::
            sizeLinesN c.route.box p.box p.pure.get.toOption), 1) } (some f) with warnings := notes proofs }
        if c.io != .none then
          return judged { warnings := notes proofs, error? := some (s!"The correctness theorem does not apply: the program has input or output, and {p.refusal}.\n\
            The theorems of the program: {proofs.verdict}", 1) }
        let a ← validateNested p proofs.verdict o s
        return judged { a with warnings := notes proofs ++ a.warnings }
  -- The program that `run` compiles with the same options. Without the option `checked` its source is not always `o`: the typed environment can refuse the
  -- replacements, and `o` is then the source without them (`sourceQuick`, which needs the result of `sourceWithin` in one case)
  let q ← (if c.guarantee then sourceOf { c with replace := false, unfold := 0 } e else if c.checked then pure o else sourceQuick c e first? (some o) : MetaM _).run'
  let (ds, out) := match ← compile c e (some q) with
    | .ok p => (p.pure.get, p.out.get)
    | .error r => (.error r, .error r)
  let refused? ← refusedByRun c out
  let text? := out.toOption.map (·.text)
  let a ← if q.replaced == o.replaced && q.unfolded == o.unfolded then validate c proofs.verdict ds out (o, cs) else do
    let ds := kernelPure c.route.box o.src
    let out := ds >>= emit c
    let a ← validate c proofs.verdict ds out (o, cs)
    -- the theorem is about the source `o`, which `run` compiles with the option `checked` only
    pure <| if c.guarantee || refused?.isSome || a.error?.isSome || out.toOption.map (·.text) == text? then a else otherProgram "checked" (theoremOf c o).1 a
  -- with the option `guarantee` the command looks for the theorem only if the program has a λpure program
  let a ← if c.guarantee && !ds.toBool then pure (refusedAnswer a refused?) else validateMore c proofs.verdict e o a refused? text? tried?
  return { answer := { a with warnings := notes proofs ++ a.warnings }, source? := some q, text?, strong? := tried?.map .error }

/-- **The judgement about a program with the front `.compiler`**, for `validate` and for the option `checked`. `p` is the program of the term `e`, `proofs` and `notes` are as in
`judgeKernel`, and `replaced` are the lines of `proofsOf`: the functions whose companion fails `recClaim`. The program of the theorem has the equation of the companion, which is then no
equation of the definition: the premise `SrcEval` can have no instance, and the theorem says nothing. The search for the premises comes after this test, since it can take long to
find no certificate for such a program. -/
def judgeCompiler {c : Config} (p : Compiled c) (e : Lean.Expr) (proofs : RCBDriver.Proofs.Report) (notes : RCBDriver.Proofs.Report → Array String) (replaced : Array String) :
    CoreM Answer := do
  let refuse (r : Refusal) : Answer := (Failure.refused r).answer
  let sizes := sizeLinesC p.pure.get.toOption
  if let some f ← refusedByRun c p.out.get then
    return { refusedAnswer { error? := some ("\n".intercalate (s!"The theorems of the program: {proofs.verdict}" :: sizes), 1) } (some f) with warnings := notes proofs }
  let out ← validOK c p.out.get
  unless replaced.isEmpty do
    return { validateCompiler p out proofs.verdict (.error s!"recClaim: {"; ".intercalate replaced.toList}") with warnings := proofs.lines.toArray }
  let r ← hypothesesWithin p e
  match r with
  | .error _ | .ok (.direct ..) | .ok (.assumed ..) => return { validateCompiler p out proofs.verdict r with warnings := notes proofs }
  | .ok (.nested _ eqns _) =>
    let proofs ← proofs.more (← getEnv) eqns
    if let some m := proofs.refusal c.allowSorry then return refuse ⟨"proofs", m⟩
    return { validateCompiler p out proofs.verdict r with warnings := notes proofs }
  | .ok (.replaced o cmp value) =>
    let proofs ← proofs.more (← getEnv) (replTheorems (← getEnv) o)
    if let some m := proofs.refusal c.allowSorry then return refuse ⟨"proofs", m⟩
    let (o', a) ← match out with
      | .ok x => pure x
      | .error w => return { warnings := notes proofs, error? := some ("\n".intercalate (s!"The correctness theorem says nothing about this program. {w}" :: sizes), 1) }
    return { warnings := notes proofs, out := "\n".intercalate <| [s!"The correctness theorem applies ({compilerThm "the kernel term with replacements"}).", premiseLine true "lcnfPure gives a program" "",
      premiseLine true (textLine o') "",
      premiseLine true s!"natDeclB, wcheck, adeqGen, {cmp}" "", premiseLine true "replCheckD" ""] ++ value.lines "SrcEval, IsNatVal" ++
      ["The theorem uses the axiom Cardinal.exists_inaccessibles.",
      s!"The theorems of the program: {proofs.verdict}"] ++ replLines o ++ sizes ++ mlirLine a ++ [conclusionLine o' c.io] }

/-- The answer for a term. The proofs come first (`RCBDriver.Proofs`): Lean's kernel is asked again about the term and everything that it
reaches. The names of the source are looked at too, since it has the equations `f.eq_def`, which the term does not reach, and the theorems of
its replacements. `layout` is for the mode `data`. -/
def answerTerm (c : Config) (e : Lean.Expr) (act : Action) (layout : Layout := { types := "" }) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  if c.io != .none then
    -- `erase` is also what `--keep-ast` asks for. For the mode `data` see `answerData`
    -- `mlir` and `llvm` write the module that `exe` links with the driver
    unless c.io == .data || act matches .exe _ | .mlir _ | .llvm _ | .erase _ | .validate do
      return ← refuse ⟨"option `io`", "it is for `exe`, `mlir`, `llvm` and `validate` only"⟩
    unless c.front == .kernel do return ← refuse ⟨"option `io`", "it needs `front := .kernel`"⟩
  if c.guarantee && act matches .run | .exe _ | .lib _ | .mlir _ | .llvm _ | .validate then
    if c.front != .kernel then return ← refuse (notGuaranteed "it needs `front := .kernel`")
    if c.io != .none then return ← refuse (notGuaranteed "the program has input or output (option `io`)")
  let tp ← IO.monoMsNow
  let (proofs, replaced) ← proofsOf c e act
  let proofsMs ← since tp
  let notes (r : RCBDriver.Proofs.Report) : Array String := r.lines.toArray ++ replaced
  if let some m := proofs.refusal c.allowSorry then return ← refuse ⟨"proofs", m⟩
  -- the source of the kernel front is made once: it tells whether the program has primitive types, and the other way goes on with it. With the option
  -- `guarantee` no program goes the other way: the class has the programs with byte arrays and strings, by their definitions in Lean
  let first? : Option RCBDriver.Source ← if c.front == .kernel && c.io == .none && !(act matches .erase _) then some <$> (sourceOf c e).run' else pure none
  if let some o := first?.filter fun _ => !c.guarantee then
    match ← primOfKernel c e o with
    | some (.ok r) => return ← answerPrims c r act proofs notes
    | some (.error r) => match act with
      | .validate => return { warnings := notes proofs, error? := some ("\n".intercalate (s!"The correctness theorem does not apply. {Failure.refused r}" ::
          (← (primSizes c e).run')), 1) }
      | _ => return { ← refuse r with warnings := notes proofs }
    | none => pure ()
  match act with
  | .erase file => return ← match ← eraseText e with
    | .ok t => deliver { warnings := notes proofs } file t
    | .error r => refuse r
  | .validate => if c.front == .kernel then return (← judgeKernel c e first? proofs notes).answer
  | _ => pure ()
  let t0 ← IO.monoMsNow
  -- with the option `checked` the command compiles the source that the judgement is about. The option `guarantee` asks for more, and has its own source
  let judged? ← if c.front == .kernel && c.checked && !c.guarantee && act.writes then some <$> judgeKernel c e first? proofs notes else pure none
  if let some j := judged? then
    if let some a := checkedRefusal j.answer then return a
  let source? : Option RCBDriver.Source ← if c.front != .kernel then pure none else (do
      if c.guarantee then return some (← sourceOf { c with replace := false, unfold := 0 } e)
      if let some o := judged?.bind (·.source?) then return some o
      if c.checked then return some (← withCurrHeartbeats <| sourceWithin c e first?).1
      return some (← sourceQuick c e first?) : MetaM _).run'
  let p? ← compile c e source?
  -- with the front `.compiler` the way for primitive types is taken where the route of `compile_correct_compiler` gives no text
  let mut primWhy : Option Refusal := none
  if c.front == .compiler && c.io == .none && (match p? with | .ok p => (p.lcnf matches .error _) | .error _ => true) then
    if let some f := e.constName? then
      match ← primOfCompiler c f with
      | some (.ok r) => return ← answerPrims c r act proofs notes
      | some (.error r) => primWhy := some r
      | none => pure ()
  let p ← match p? with
    | .ok p => pure p
    | .error r =>
      let r := match primWhy with
        | some w => { r with construct := s!"{r.construct}. The way for programs with arrays, byte arrays and strings does not take it either: {w}" }
        | none => r
      let warnings := notes proofs
      match act with
      | .validate => return { warnings, error? := some ("\n".intercalate (s!"The correctness theorem does not apply. {Failure.refused r}" ::
          (← if primWhy.isSome then (primSizes c e).run' else pure .nil)), 1) }
      | _ => return { ← refuse r with warnings }
  let proofs ← match p.source? with
    | some o => do
      let eqs ← unfoldEquations o
      proofs.more (← getEnv) (o.leanNames ++ replTheorems (← getEnv) o ++ eqs)
    | none => match p.nested? with
      | some s => proofs.more (← getEnv) (s.names ++ Middle.NestFront.eqnNames s)
      | none => pure proofs
  if let some m := proofs.refusal c.allowSorry then return ← refuse ⟨"proofs", m⟩
  let env ← getEnv
  let logical := match p.source? with
    | some o =>
      if o.unreplaced then
        #[s!"compiled without replacements, since the correctness theorem applies only so: \
          {showSome (o.refused.map fun (f, g, w) => s!"`{f}` by `{g}` ({w})")}. The program can be slower"]
          ++ logicalWarning env o (p.logical.filter fun (f, _) => (o.refused.lookup f).isNone)
      else logicalWarning env o p.logical
    | none => match p.nested?, source? with
      | some s, some o => logicalWarning env o (logicalDefs env s p.box) ++ (withoutSteps env o p.box !(p.nestedTypes s).isEmpty).toArray
      | _, _ => #[]
  let slower := (p.source?.map fun o => slowerWarning c env o p.box).getD #[]
  let warnings := notes proofs ++ logical ++ slower ++ unprovedWarning p.unproved ++ if c.guarantee then #[] else (match c.io, p.source? with
    | .none, _ => scope p act
    | _, some o => ioScope c o (judged?.bind (·.strong?))
    | _, none => if p.nested?.isNone then #[] else #[s!"no correctness theorem covers this program: it has input or output, and {p.refusal}"])
  match act with
  | .validate => judgeCompiler p e proofs notes replaced
  | .eval => return { evaluate c p.box with warnings }
  | .astBox => return { out := (Serialize.to_sexpr (.untyped p.box.1 (some p.box.2) : _root_.Program)).toString, warnings }
  | .astPure => match p.pure.get with
    | .ok ds =>
      let ts ← ds.mapM fun d => return toString (← ppDecl' d .impure)
      return { out := "\n\n".intercalate ts.toList, warnings }
    | .error r => refuse r
  | _ =>
    match p.pure.get with
    | .error r => refuse r
    | .ok ds =>
      let t1 ← since t0
      let out ← if c.guarantee then guaranteedOutput p e p.source? else pure p.out.get
      match out with
      | .error r => refuse r
      | .ok o =>
        let code ← match ← (acceptOutput c act.target o (layout := layout)).run with
          | .ok a => pure a
          | .error f => return { f.answer with warnings }
        if c.guarantee then
          if let .error r := modelOK o then return ← refuse r
        let t2 ← since t0
        if c.checked && c.front == .compiler then
          if let some a := checkedRefusal (← judgeCompiler p e proofs notes replaced) then return a
        if c.checked && !c.guarantee && c.front == .kernel then
          -- the judgement was about this text; a difference would be an error of the command
          unless judged?.bind (·.text?) == some o.text do
            return ← refuse ⟨"option `checked`", "the program of the theorem has another text than the compiled one"⟩
        let premises := if c.checked || c.guarantee then "hold" else "not computed"
        let tr : Array String := #[s!"config={(repr c).pretty 1000}"] ++ p.trace ++ #[s!"lambdapure_decls={ds.size}",
          s!"mlir_bytes={o.text.utf8ByteSize}", s!"front_and_passes_ms={t1}", s!"compile_ms={t2}", s!"premises={premises}",
          s!"premises_ms={(← since t0) - t2}", s!"proofs_checked={proofs.checked}", s!"proofs_ms={proofsMs}",
          s!"axioms={", ".intercalate (proofs.axioms.map fun a => toString a.1)}"]
        withCode c act (pure code) { warnings := warnings ++ numbersWarning o, trace := tr.push (numbersTrace o) ++ (← boxLines c p.beforeM) ++ (← passLines c ds) }

/-- The value of a λpure program by the interpreter of the theorem. -/
def evaluatePure (c : Config) (ds : Array (Decl .impure)) : Answer :=
  match LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) c.fuel LcnfProof.PassB.mainName with
  | .ok (.num n) => { out := toString n }
  | .ok _ => { error? := some ("the value is not a number (option `result`: `.unary` reads Rocq's `nat`, `.apply n` applies a function)", 4) }
  | .stuck => { error? := some ("the program is stuck (option `result`: `.unary` reads Rocq's `nat`, `.apply n` applies a function)", 4) }
  | .timeout => { error? := some (s!"no value after {c.fuel} steps (option `fuel`)", 4) }

/-- What the result of a λpure file is. `ds` is its program for the option `r`. With `.unary` the program computes a number from
whatever the entry returns, so the entry itself is looked at: its values must have the shape of a number in unary. -/
def pureKind (r : PureResult) (text : String) (ds : Array (Decl .impure)) : Kind :=
  match r with
  | .unary => match pureFile .value text with
    | .ok ds' => match kindOf ds' (fun _ => true) with
      | .unary => .number
      | .number => .object "a machine number, not one in unary (option `result`)"
      | .object w => .object w
      | .unknown h => .unknown h
    | .error _ => .unknown
  | .value | .bool | .apply _ =>
    let hint (_ : Unit) : String := if kindOf ds (fun _ => true) matches .unary then " (if it is a number in unary, the option `result` reads it)" else ""
    match kindOf ds with
    | .number => .number
    | .unary => .object "a number in unary (option `result`)"
    | .object w => .object (w ++ hint ())
    | .unknown h => .unknown (h ++ hint ())

/-- The options that `emitFile` has changed, for a message of `validate`. -/
def withOptions (c c' : Config) : String :=
  if c.reuse != c'.reuse then " with the option `{ reuse := false }`, which the command takes" else
  if c.without != c'.without then s!" without the optional passes on λpure{if c'.inline && c'.optimize then " but `kernels`" else ""}, which the command leaves out here" else ""

/-- The answer for a λpure file. The text is that of `emitFile`. -/
def answerPure (c : Config) (text : String) (act : Action) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  match pureFile c.result text with
  | .error r => match act with
    | .validate => return { error? := some (s!"The theorem for λpure files does not apply. {r}", 1) }
    | _ => refuse r
  | .ok ds => match act with
    | .erase _ | .astBox => return { error? := some ("the input is a λpure program, and there is no way back to λ□", 2) }
    | .eval => return evaluatePure c ds
    | .astPure =>
      let ts ← ds.mapM fun d => return toString (← ppDecl' d .impure)
      return { out := "\n\n".intercalate ts.toList }
    | _ =>
      let kind := pureKind c.result text ds
      -- The reader of numbers in unary has no meaning at another value, so such a program is refused here, as `lboxKind` does for λ□.
      let done : Except Refusal (Config × Output) := match c.result, kind with
        | .unary, .object w => .error ⟨"option `result`", s!"the result is not a number in unary: {w}"⟩
        | .unary, .unknown h => .error ⟨"option `result`", s!"the compiler cannot tell whether the result is a number in unary{h}"⟩
        | _, _ => emitFileArr c ds
      let withSizes (s : String) (l : List String := .nil) : String := "\n".intercalate (s :: (sizeLinesC (some ds) ++ l))
      -- the answer of `validate`, also for the option `checked`
      let judge : IO Answer := match done with
        | .error r => return { error? := some (withSizes s!"The theorem for λpure files does not apply. {Failure.refused r}", 1) }
        | .ok (c', o) => return match ← validOK c' (.ok o) fun _ => kind with
          | .error f => { error? := some (withSizes s!"The theorem for λpure files says nothing about this program. {f}", f.code) }
          | .ok (o, a) => { out := withSizes (s!"The correctness theorem for λpure files applies (`{fileThm}`){withOptions c c'}.\n" ++
            "Not computed: that the program has a value. If it has one, this is a number.") (mlirLine a ++ [conclusionLine o]) }
      if act matches .validate then return ← judge
      if c.checked then
        if let some a := checkedRefusal (← judge) then return a
      match done with
      | .error r => refuse r
      | .ok (c, o) => withCode c act (acceptOutput c act.target o fun _ => kind) { warnings := numbersWarning o, trace := #[
          s!"config={(repr c).pretty 1000}", s!"lambdapure_decls={ds.size}", s!"mlir_bytes={o.text.utf8ByteSize}", numbersTrace o] ++ (← passLines c ds) }

/-- What the result of a λ□ file is for the option `r`: the option to compile with, the kind, and the type of the result.

The program is compiled for a number in unary, a Boolean or a function only if its value is known to be of a type that `LBComputes` allows,
since the reader of numbers in unary has no meaning at another value, and a `case` in λpure looks at the tag only. For a function also each
`match` that can get the argument must be one on its type. A program whose value is known to be of the type `nat` needs no option. In a block
of several inductive types the names of the constructors do not tell the types apart, so these types are left out. -/
def lboxKind (r : PureResult) (p : GlobalDeclarations × LBTerm) : Except Refusal (PureResult × Kind × Option InductiveId) :=
  let single (i : InductiveId) : Bool := match p.1.find? (·.1 == i.mutualBlockName) with
    | some (_, .inductiveDecl m) => m.bodies.length == 1
    | _ => false
  let value (p' : GlobalDeclarations × LBTerm) : Except Refusal (Array (Decl .impure)) := match LBoxEntry.pureLB rounds p' with
    | .ok (_, ds) => .ok ds
    | .error m => .error (lboxRefusal p' m)
  let unaries := (p.1.map fun d => (⟨d.1, 0⟩ : InductiveId)).filter fun i => LBoxEntry.isNatB p.1 i && single i
  let refuse {α : Type} (m : String) : Except Refusal α := .error ⟨"option `result`", m⟩
  let known (what : String) : Shape → Except Refusal (PureResult × Kind × Option InductiveId)
    | .ofType i => .ok (r, .number, some i)
    | .number => refuse s!"the result is a machine number, not {what}"
    | .other w => refuse s!"the result is not {what}: {w}"
    | .unknown => refuse s!"the compiler cannot tell that the result is {what}"
  match r with
  | .value => do
    match shapeOf (← value p) ((LBoxEntry.natsOf p.1).filter single) with
    | .ofType i => return (.unary, .number, some i)
    | .number => return (r, .number, none)
    | .other w => return (r, .object w, none)
    | .unknown => return (r, .unknown " (option `result`)", none)
  | .unary => do known "a number in unary" (shapeOf (← value p) unaries)
  | .bool => match LBoxEntry.boolOf? p.1 with
    | some (i, _) => do known s!"a Boolean of the type `{typeName i}`" (shapeOf (← value p) ((List.cons i .nil).filter single))
    | none => refuse (LBoxEntry.typeMsg "bool" (LBoxEntry.boolsOf p.1).length)
  | .apply m => match LBoxEntry.natOf? p.1 with
    | some i =>
      if !single i then refuse s!"the type `{typeName i}` is one of a block of several types" else do
        let ds ← value (p.1, .app p.2 (LBoxEntry.unaryT i m))
        known s!"a number in unary, from a function on the type `{typeName i}`" (shapeOf ds unaries (some i))
    | none => refuse (LBoxEntry.typeMsg "nat" (LBoxEntry.natsOf p.1).length)

/-- What the program must compute for `file_correct` to say something about a λ□ file: `LBComputes` in words. `i?` is the type of the result. -/
def lboxAssumes (r : PureResult) (i? : Option InductiveId) (p : GlobalDeclarations × LBTerm) : String :=
  let T := match i? with
    | some i => s!"`{typeName i}`"
    | none => "unknown"
  match r with
  | .value => "a machine integer"
  | .unary => s!"a number of the type {T}"
  | .bool => s!"a Boolean of the type {T}"
  | .apply n => s!"at the number {n} of the type {match LBoxEntry.natOf? p.1 with | some i => s!"`{typeName i}`" | none => "unknown"} \
      a number of the type {T}"

/-- The name of a result, for a message. -/
def PureResult.show : PureResult → String
  | .value => "value"
  | .unary => "unary"
  | .bool => "bool"
  | .apply n => toString n

/-- What is proved about the code without reference counts. The value of a program for `.value` and `.bool` is a machine integer, which is
not first order (`FoVal`), so the theorem has no instance there. -/
def oldTheorem : PureResult → String
  | .value | .bool => "No theorem covers the number that it prints."
  | .unary | .apply _ => "The theorem `LBoxEntry.lbox_veir_correct_split` covers the value that it returns, not the reading of the number from it. \
      It assumes a run-time system that meets `RuntimeContract` and whose model is adequate for the module (`ModelAdequate`)."

/-- The code without reference counts for a λ□ program that the route with counts refuses with `why`, if the command accepts that code. `r` and `kind` are those of `lboxKind`. -/
def acceptOld (c : Config) (t : Target) (r : PureResult) (kind : Kind) (p : GlobalDeclarations × LBTerm) (why : Refusal) : M (Accepted c t × Array (Decl .impure)) :=
  match lboxOld r p with
  | .error _ => throw (.refused why)
  | .ok ds =>
    let kind : Kind := match r with
      | .value | .bool => kind
      | .unary | .apply _ => .unary -- `main` reads the number, and checks its shape
    match lboxCode ds fun _ => kind with
    | .error _ => throw (.refused why)
    | .ok code => return (← acceptCode c t code, ds)

/-- The answer for a λ□ program that the route with reference counts refuses with `why`: the code without counts, with a warning. -/
def answerOld (c : Config) (r : PureResult) (kind : Kind) (p : GlobalDeclarations × LBTerm) (why : Refusal) (act : Action) : CoreM Answer := do
  match ← (acceptOld c act.target r kind p why).run with
  | .error f => return f.answer
  | .ok (a, ds) => withCode c act (pure a) {
      warnings := #[s!"the code of this program frees no memory: the route with reference counts refuses the program. {why}. {oldTheorem r}"]
      trace := #["lbox_route=no counts", s!"lbox_decls={p.1.length}", s!"lambdapure_decls={ds.size}", s!"mlir_bytes={a.code.text.utf8ByteSize}"] }

/-- The answer for a λ□ file. -/
def answerBox (c : Config) (text : String) (act : Action) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  let p ← match LBoxEntry.readLB text with
    | .ok p => pure p
    | .error m => match act with
      | .validate => return { error? := some (s!"The theorem for λ□ files does not apply. {Failure.refused (readerRefusal text m)}", 1) }
      | _ => return ← refuse (readerRefusal text m)
  match act with
  | .erase file => return ← deliver {} file text
  | .astBox => return { out := (Serialize.to_sexpr (.untyped p.1 (some p.2) : _root_.Program)).toString }
  | .eval => match LBoxEntry.inputLB p c.result.lres with
    | .ok (p', _) => return evaluate c p'
    | .error m => return ← refuse ⟨"λ□ route", m⟩
  | _ => pure ()
  let t0 ← IO.monoMsNow
  let (r, kind, type?) ← match lboxKind c.result p with
    | .ok k => pure k
    | .error e => match act with
      | .validate =>
        -- there is a λpure program for the value of the file, whatever its type is
        let ds? := (lboxFile .value text c.route.box).toOption.map (·.2)
        return { error? := some ("\n".intercalate (s!"The theorem for λ□ files does not apply. {Failure.refused e}" :: sizeLinesC ds?), 1) }
      | _ => return ← refuse e
  let pure? := lboxFile r text c.route.box
  if act matches .astPure then
    match pure? with
    | .error e => return ← refuse e
    | .ok (_, ds) =>
      let ts ← ds.mapM fun d => return toString (← ppDecl' d .impure)
      return { out := "\n\n".intercalate ts.toList }
  let done : Except Refusal (Array (Decl .impure) × Config × Output) := do
    let (_, ds) ← pure?
    return (ds, ← emitFileArr c ds)
  let withSizes (s : String) (l : List String := .nil) : String := "\n".intercalate (s :: (sizeLinesC (pure?.toOption.map (·.2)) ++ l))
  -- the answer of `validate`, also for the option `checked`
  let judge : IO Answer := match done with
    | .error e => return match ← (acceptOld c .exe r kind p e).run with
      | .error f => { error? := some (withSizes s!"The theorem for λ□ files does not apply. {f}", f.code) }
      | .ok _ => { error? := some (withSizes s!"The theorem for λ□ files does not apply. {e}. The command compiles the program without reference counts." , 1) }
    | .ok (_, c', o) => return match ← validOK c' (.ok o) fun _ => kind with
      | .error f => { error? := some (withSizes s!"The theorem for λ□ files says nothing about this program. {f}", f.code) }
      | .ok (o, a) => { out := withSizes s!"The correctness theorem for λ□ files applies (`{fileThm}`, with the result `{r.show}`\
          {withOptions c c'}) if the program computes {lboxAssumes r type? p}.\nNot computed: that it does." (mlirLine a ++ [conclusionLine o]) }
  if act matches .validate then return ← judge
  if c.checked then
    if let some a := checkedRefusal (← judge) then return a
  match done with
  | .error e => answerOld c r kind p e act
  | .ok (ds, c, o) =>
    let boxes ← match LBoxEntry.inputLB p r.lres with
      | .ok (p', _) => boxLines c (Middle.Unrec.unrecProg rounds p') (LBoxEntry.keepPar p'.1)
      | .error _ => pure #[]
    withCode c act (acceptOutput c act.target o fun _ => kind) { warnings := numbersWarning o, trace := #[s!"config={(repr c).pretty 1000}",
      numbersTrace o, "lbox_route=counts", s!"result={r.show}", s!"lbox_decls={p.1.length}", s!"lambdapure_decls={ds.size}", s!"compile_ms={← since t0}",
      s!"mlir_bytes={o.text.utf8ByteSize}"] ++ boxes ++ (← passLines c ds) }

/-- The answer for a file: λpure or λ□. -/
def answerFile (c : Config) (path : String) (act : Action) : CoreM Answer := do
  let text ← try IO.FS.readFile path catch _ => return { error? := some (s!"cannot read the file {path}", 2) }
  if isPureText text then answerPure c text act else answerBox c text act

/-- The answer for a program with first-order types, which takes `args` arguments. -/
def answerData (c : Config) (e : Lean.Expr) (layout : Layout) (args : Nat) (act : Action) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  match act with
  | .run => if args != 0 then return ← refuse ⟨"run", s!"the program is a function with {args} argument{if args == 1 then "" else "s"}: apply it, \
      or make an executable with `exe`, which takes the arguments"⟩
  | .exe _ | .lib _ | .erase _ | .validate => pure ()
  | _ => return ← refuse ⟨"the type of the program", "a program that is no number is for `exe`, `run`, `lib` and `validate`"⟩
  answerTerm { c with io := .data } e act layout

/-- **The compiler behind both forms of the command.** -/
def answer : Backend := fun c i act =>
  if let some n := c.without.find? (!passNames.contains ·) then
    return { error? := some (s!"option `without`: there is no pass `{n}`. The passes: {", ".intercalate passNames}", 2) } else
  if act matches .passes then return { out := (passList c).trimAsciiEnd.toString } else
  if act matches .lib _ && !(i matches .data ..) then
    return (Failure.refused ⟨"lib", "it needs the names of definitions in Lean"⟩).answer else
  match i with
  | .term e => answerTerm c e act
  | .data e layout args => answerData c e layout args act
  | .file f =>
    if c.guarantee then
      return (Failure.refused ⟨"option `guarantee`", "it needs a Lean program: the theorems for files leave open that the program has a value"⟩).answer
    else if c.io == .none then answerFile c f act
    else return (Failure.refused ⟨"option `io`", "it needs a Lean program, not a file of λ□ or λpure"⟩).answer

end Hydropus
