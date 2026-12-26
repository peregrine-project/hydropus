import Hydropus.Print.LlvmRead
import Hydropus.Tools
import LBBoundary.Parse.Program

/-!
# The one function behind `#hydropus` and the shell tool

`answer` takes the options, a term or a λ□ file, and a request, and gives the answer. The commands load this module into an
environment of its own (`Hydropus/Command.lean`).
-/

open Lean Lean.Compiler.LCNF Erasure

namespace Hydropus

/-- Time in ms since `t`. -/
def since (t : Nat) : IO Nat := return (← IO.monoMsNow) - t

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

/-- Before a text is written: the module is inside what the verified readers take back. Then `llvmText m` reads as `m` with signed constants
(`Hydropus.Print.readLlvm_llvmText`), and so does `m.print` (`Hydropus.Print.readMlir_print`). -/
def checkPrintable (code : Code) : Except Refusal Unit :=
  match code.module?.get with
  | none => .error ⟨"printer", "no module"⟩
  | some m =>
    if m.print != code.text then .error ⟨"printer", "the text is not the print of the module"⟩
    else if Hydropus.Print.printableB m then .ok ()
    else .error ⟨"printer", "the module is outside what the verified readers take back (`printableB`)"⟩

/-- What to do with the code of a program: the actions that need it. -/
def withCode (c : Config) (code : Code) (a : Answer) (act : Action) : CoreM Answer := do
  let t ← IO.monoMsNow
  let done (r : Except Failure Answer) : CoreM Answer := do
    match r with
    | .ok a => return { a with trace := a.trace.push s!"tools_ms={← since t}" }
    | .error f => return { f.answer with warnings := a.warnings, trace := a.trace }
  let mut a := a
  if act matches .mlir _ | .llvm _ | .exe _ | .run then
    if let .error r := checkPrintable code then
      return { (Failure.refused r).answer with warnings := a.warnings, trace := a.trace }
    a := { a with trace := a.trace.push s!"printable_ms={← since t}" }
  match act with
  | .mlir file =>
    if let some f := file then IO.FS.writeFile (statsFile f) ("\n".intercalate a.trace.toList ++ "\n")
    deliver a file code.text
  | .llvm (some f) => done (← (do writeLlvm c code f; return a : M Answer).run)
  | .llvm none => done (← (ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := IO) do
      writeLlvm c code (dir / "prog.ll")
      return { a with out := ← IO.FS.readFile (dir / "prog.ll") } : M Answer).run)
  | .exe f => done (← (do writeExe c code f; return a : M Answer).run)
  | .run => done (← (do return { a with out := ← runCode c code } : M Answer).run)
  | _ => return a

/-- A line of `validate`. -/
def premiseLine (holds : Bool) (name detail : String) : String :=
  s!"{if holds then "holds" else "FAILS"}  {name}{if holds || detail.isEmpty then "" else s!": {detail}"}"

/-- The answer of `validate` for the front `.compiler`: the hypotheses of `Hydropus.compile_correct_compiler`, which is
`Middle.Inline.Hyd.lcnfVeirHyd_mode` at the options of the configuration, or the one that fails. -/
def validateCompiler {c : Config} (p : Compiled c) : Answer :=
  match p.lcnf with
  | .error w => { error? := some (s!"The correctness theorem does not apply.\n{premiseLine false (lcnfWhy w) ""}\nThe text that the \
      command writes is not that of the theorem.", 1) }
  | .ok P =>
    let program := [premiseLine true "lcnfPure gives a program" "", premiseLine true "Route.text gives a text" ""]
    match P.run.hyps with
    | .error w => { error? := some ("The correctness theorem does not apply.\n" ++
        "\n".intercalate (program ++ [premiseLine false (lcnfWhy w) ""]), 1) }
    | .ok _ => { out := "The correctness theorem applies (Hydropus.compile_correct_compiler, from Middle.Inline.Hyd.lcnfVeirHyd_mode).\n" ++
        "\n".intercalate (program ++ [premiseLine true "natDeclB" "", premiseLine true "wcheck" "", premiseLine true "adeqGen" "",
          premiseLine true "klSimE" "",
          "not computed  BudgetR: the run handles fewer than 2^32 references, counted over the whole run",
          "not computed  SrcEval, IsNatVal: the program has a value, a number",
          "The theorem leaves open that the program overflows 63 bits (Overflow63N). It uses the axiom Cardinal.exists_inaccessibles."]) }

/-- A constant of the user's program, or the text of a message, for a message. -/
def showDefShort (n : Name) : String :=
  if Middle.Inline.Hyd.Prep.isMessage n then s!"the text {repr (n.getString!)}" else s!"`{n}`"

/-- The first names of a list, and how many more there are. -/
def showSome (l : List String) (max : Nat := 4) : String :=
  ", ".intercalate (l.take max) ++ if l.length > max then s!" and {l.length - max} more" else ""

/-- The answer of `validate`: which theorem applies, or which check fails and at which construct. -/
def validate (c : Config) (o : RCBDriver.Source) : CoreM Answer := do
  let s := o.src
  let ds := kernelPure s
  let r := ds >>= emit c
  let cs := checks c.envFuel o.toUserSource
  let line := premiseLine
  let why {α : Type} : Except Refusal α → String
    | .ok _ => ""
    | .error e => toString e
  let lines := cs.map (fun k => line k.holds k.name k.detail) ++
    [line ds.toBool "compileK4E 3 gives a program" (why ds)] ++
    (if ds.toBool then [line r.toBool "Route.text gives a text" (why r)] else []) ++
    ["not computed  BudgetR: the run handles fewer than 2^32 references, counted over the whole run",
     "not computed  LeanMN.Eval: the program has a value, a number"] ++
    (if o.panics.isEmpty then [] else [s!"A panic is `default` in {showDefs o.panics}; `prepCheckD` compares \
      each changed definition with the old one."]) ++
    (if o.axioms.isEmpty then [] else [s!"In the user's program of the theorem the constants that only messages of panics and scripts of \
      default proofs mention are axioms: {showSome (o.axioms.map showDefShort)}."])
  let table := "\n".intercalate lines
  if cs.all (·.holds) && r.toBool then
    return { out := s!"The correctness theorem applies (Hydropus.compile_correct, from \
      Middle.Inline.Hyd.Prep.prep_value).\n{table}" }
  else return { error? := some (s!"The correctness theorem does not apply.\n{table}", 1) }

/-- What a user should know about the theorem at a program that the command compiles to `act`. For the kernel front this is a warning for
the actions that write or run code, unless the option `checked` computes the premises. The two cheap premises are computed (`frontChecks`);
the typed environment is not, since it may take many seconds. -/
def scope {c : Config} (p : Compiled c) (act : Action) : Array String :=
  match c.front with
  | .kernel => match act, c.checked, p.source? with
    | .mlir _, false, some o | .llvm _, false, some o | .exe _, false, some o | .run, false, some o =>
      match (frontChecks o.src).find? (!·.holds) with
      | some k => #[s!"the correctness theorem does not apply to this program: {k.name}: {k.detail}"]
      | none => #["it was not computed whether the correctness theorem applies to this program: the check of the typed environment \
          (`prepCheckD`) was not run (`#hydropus validate`, or the option `checked`)"]
    | _, _, _ => #[]
  | .compiler => match p.lcnf with
    | .error w => #[s!"no theorem covers this program with `front := .compiler`: {lcnfWhy w}"]
    | .ok _ => if c.checked then #[] else
      #["the hypotheses of the theorem for `front := .compiler` are not computed (`validate`, or the option `checked`)"]

/-- The answer for a term. -/
def answerTerm (c : Config) (e : Lean.Expr) (act : Action) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  match act with
  | .erase file => return ← match ← eraseText e with
    | .ok t => deliver {} file t
    | .error r => refuse r
  | .validate => if c.front == .kernel then return ← validate c (← (sourceOf c e).run')
  | _ => pure ()
  let t0 ← IO.monoMsNow
  let p ← match ← compile c e with
    | .ok p => pure p
    | .error r => match act with
      | .validate => return { error? := some (s!"The correctness theorem does not apply. {r}", 1) }
      | _ => return ← refuse r
  let warnings := scope p act
  match act with
  | .validate => return validateCompiler p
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
      match p.out.get with
      | .error r => refuse r
      | .ok o =>
        let t2 ← since t0
        let mut premises := "not computed"
        if c.checked then
          if let .error w := p.premises then
            return ← refuse ⟨"the correctness theorem does not apply (option `checked`)", w⟩
          premises := "hold"
        let tr : Array String := #[s!"config={(repr c).pretty 1000}"] ++ p.trace ++ #[s!"lambdapure_decls={ds.size}",
          s!"mlir_bytes={o.text.utf8ByteSize}", s!"front_and_passes_ms={t1}", s!"compile_ms={t2}", s!"premises={premises}",
          s!"premises_ms={(← since t0) - t2}"]
        withCode c (o.code c) { warnings, trace := tr } act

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
    | .error _ => .object "a value of which the compiler cannot tell whether it is a number"
  | .value | .apply _ => match kindOf ds with
    | .unary => .object "a number in unary (option `result`)"
    | .object w => match kindOf ds (fun _ => true) with
      | .unary => .object s!"{w} (if it is a number in unary, the option `result` reads it)"
      | _ => .object w
    | k => k

/-- The answer for a λpure file. -/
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
    | .validate => match emit c ds with
      | .ok _ => return { out := "The correctness theorem for λpure files applies (`Hydropus.pure_file_correct`).\n" ++
          "Not computed: that the program has a number as its result, and the run handles fewer than 2^32 references, counted over the whole run (`BudgetR`)." }
      | .error r => return { error? := some (s!"The theorem for λpure files does not apply. {r}", 1) }
    | _ => match emit c ds with
      | .error r => match c.result, pureKind c.result text ds with
        | .unary, .object w => refuse { r with construct := s!"{r.construct}. The result is not a number in unary: {w}" }
        | _, _ => refuse r
      | .ok o => withCode c (o.code c fun _ => pureKind c.result text ds) { trace := #[s!"config={(repr c).pretty 1000}", s!"lambdapure_decls={ds.size}",
          s!"mlir_bytes={o.text.utf8ByteSize}"] } act

/-- The answer for a file: λpure or λ□. -/
def answerFile (c : Config) (path : String) (act : Action) : CoreM Answer := do
  let refuse (r : Refusal) : CoreM Answer := return (Failure.refused r).answer
  let text ← try IO.FS.readFile path catch _ => return { error? := some (s!"cannot read the file {path}", 2) }
  if isPureText text then return ← answerPure c text act
  match act with
  | .erase file => match LBoxEntry.readLB text with
    | .ok _ => deliver {} file text
    | .error m => refuse ⟨"reader of λ□", (m.take 300).toString⟩
  | .eval => match LBoxEntry.readLB text with
    | .ok p => return evaluate c p
    | .error m => refuse ⟨"reader of λ□", (m.take 300).toString⟩
  | _ => match lboxFile text with
    | .error r => match act with
      | .validate => return { error? := some (s!"The theorem for λ□ files does not apply. {r}", 1) }
      | _ => refuse r
    | .ok (p, ds) => match act with
      | .validate => return { out := "The checks of `LBoxEntry.lbox_veir_correct` hold. The theorem assumes that the model of the " ++
          "run-time system is adequate for the module." }
      | .astBox => return { out := (Serialize.to_sexpr (.untyped p.1 (some p.2) : _root_.Program)).toString }
      | .astPure =>
        let ts ← ds.mapM fun d => return toString (← ppDecl' d .impure)
        return { out := "\n\n".intercalate ts.toList }
      | _ => match lboxCode ds with
        | .error r => refuse r
        | .ok code => withCode c code { trace := #[s!"lbox_decls={p.1.length}", s!"lambdapure_decls={ds.size}",
            s!"mlir_bytes={code.text.utf8ByteSize}"] } act

/-- **The compiler behind both forms of the command.** -/
def answer : Backend := fun c i act =>
  match i with
  | .term e => answerTerm c e act
  | .file f => answerFile c f act

end Hydropus
