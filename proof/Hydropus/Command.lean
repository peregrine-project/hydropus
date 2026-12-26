import Hydropus.Load

/-!
# The command `#hydropus`

```
#hydropus t                        #hydropus run t
#hydropus validate t               #hydropus eval t
#hydropus mlir t to "f.mlir"       #hydropus llvm t to "f.ll"       #hydropus exe t to "f"
#hydropus erase t to "f.ast"       #hydropus ast box t              #hydropus ast pure t
#hydropus run t with { front := .compiler }
```

`t` is a closed term of type `Nat`, or a string literal, the path of a λ□ file (`"p.ast"`). Before `to` and `with`, `t` is a
name, an application, or a term in parentheses. The options are the fields of `Hydropus.Config`. `set_option trace.hydropus true`
shows sizes and times.

The module imports only Lean, and no word becomes reserved in a file that imports it.
-/

open Lean Elab Meta

namespace Hydropus

initialize registerTraceClass `hydropus

/-- A name, a literal, a term in parentheses, or an application of them. -/
syntax hydropusTerm := (notFollowedBy(&"to" str) term:max)+

/-- The options, as an instance of the structure `Hydropus.Config`. -/
syntax hydropusWith := " with " term:max

/-- `#hydropus t` compiles the closed term `t : Nat`, runs it, and shows its value. It is short for `#hydropus run t`. The other
commands are `validate`, `mlir`, `llvm`, `exe`, `erase`, `eval`, `ast box` and `ast pure`. Options are given by
`with { front := .compiler }`; they are the fields of `Hydropus.Config`. -/
syntax (name := hydropusCmd) (priority := low) "#hydropus " hydropusTerm (hydropusWith)? : command

/-- `#hydropus run t` compiles the closed term `t : Nat`, runs it, and shows its value. -/
syntax (name := hydropusRun) "#hydropus " &"run " hydropusTerm (hydropusWith)? : command

/-- `#hydropus validate t` evaluates the checks of the correctness theorem at `t`. It says which theorem applies, or which
check fails and at which construct. It writes nothing. -/
syntax (name := hydropusValidate) "#hydropus " &"validate " hydropusTerm (hydropusWith)? : command

/-- `#hydropus eval t` shows the value of `t` by the evaluator for λ□. The option `fuel` bounds the number of steps. -/
syntax (name := hydropusEval) "#hydropus " &"eval " hydropusTerm (hydropusWith)? : command

/-- `#hydropus mlir t to "f.mlir"` writes the module in the LLVM dialect of MLIR, the text of the correctness theorem, and
`f.stats` with sizes and times. Without `to` it shows the module. -/
syntax (name := hydropusMlir) "#hydropus " &"mlir " hydropusTerm (hydropusWith)? (&" to " str)? : command

/-- `#hydropus llvm t to "f.ll"` writes LLVM IR. Without `to` it shows it. -/
syntax (name := hydropusLlvm) "#hydropus " &"llvm " hydropusTerm (hydropusWith)? (&" to " str)? : command

/-- `#hydropus exe t to "f"` writes an executable that prints the value of `t`. -/
syntax (name := hydropusExe) "#hydropus " &"exe " hydropusTerm (hydropusWith)? &" to " str : command

/-- `#hydropus erase t to "f.ast"` writes the λ□ program, which Peregrine reads. Without `to` it shows it. -/
syntax (name := hydropusErase) "#hydropus " &"erase " hydropusTerm (hydropusWith)? (&" to " str)? : command

/-- `#hydropus ast box t` shows the program in λ□, and `#hydropus ast pure t` in λpure, as the compiler uses them. -/
syntax (name := hydropusAst) "#hydropus " &"ast " (&"box " <|> &"pure ") hydropusTerm (hydropusWith)? : command

/-- The program that `t` denotes, for the front of the configuration. -/
def elabInput (c : Config) (t : Term) : TermElabM Input := do
  if let some f := t.raw.isStrLit? then return .file f
  let e ← Term.elabTerm t (some (mkConst ``Nat))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasSorry then throwAbortCommand
  withRef t <| inputOf c e

/-- Elaborates the options and the term, calls the compiler, and shows the answer at the term. -/
def runAction (t : TSyntax ``hydropusTerm) (w : Option (TSyntax ``hydropusWith)) (act : Action) : Command.CommandElabM Unit := do
  -- the parser wraps each part with its `notFollowedBy` in a `group`
  let parts : Array Term := t.raw[0].getArgs.map fun p => if p.isOfKind groupKind then ⟨p.getArgs.back!⟩ else ⟨p⟩
  let some f := parts[0]? | throwUnsupportedSyntax
  let t := Syntax.mkApp f (parts.extract 1)
  Command.liftTermElabM <| withoutModifyingEnv do
    let c ← match w with
      | some w => match w with
        | `(hydropusWith| with $c:term) => evalConfig c
        | _ => throwUnsupportedSyntax
      | none => pure {}
    let i ← elabInput c t
    let b ← backend
    let a ← b c i act
    for l in a.trace do trace[hydropus] l
    for m in a.warnings do logWarningAt t m
    match a.error? with
    | some (m, _) => throwErrorAt t m
    | none => unless a.out.isEmpty do logInfoAt t a.out

/-- The file after `to`. -/
private def fileOf (f : Option (TSyntax `str)) : Option String := f.map (·.getString)

@[command_elab hydropusCmd] def elabCmd : Command.CommandElab
  | `(command| #hydropus $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .run
  | _ => throwUnsupportedSyntax

@[command_elab hydropusRun] def elabRun : Command.CommandElab
  | `(command| #hydropus run $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .run
  | _ => throwUnsupportedSyntax

@[command_elab hydropusValidate] def elabValidate : Command.CommandElab
  | `(command| #hydropus validate $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .validate
  | _ => throwUnsupportedSyntax

@[command_elab hydropusEval] def elabEval : Command.CommandElab
  | `(command| #hydropus eval $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .eval
  | _ => throwUnsupportedSyntax

@[command_elab hydropusMlir] def elabMlir : Command.CommandElab
  | `(command| #hydropus mlir $t:hydropusTerm $[$w:hydropusWith]? $[to $f:str]?) => runAction t w (.mlir (fileOf f))
  | _ => throwUnsupportedSyntax

@[command_elab hydropusLlvm] def elabLlvm : Command.CommandElab
  | `(command| #hydropus llvm $t:hydropusTerm $[$w:hydropusWith]? $[to $f:str]?) => runAction t w (.llvm (fileOf f))
  | _ => throwUnsupportedSyntax

@[command_elab hydropusExe] def elabExe : Command.CommandElab
  | `(command| #hydropus exe $t:hydropusTerm $[$w:hydropusWith]? to $f:str) => runAction t w (.exe f.getString)
  | _ => throwUnsupportedSyntax

@[command_elab hydropusErase] def elabErase : Command.CommandElab
  | `(command| #hydropus erase $t:hydropusTerm $[$w:hydropusWith]? $[to $f:str]?) => runAction t w (.erase (fileOf f))
  | _ => throwUnsupportedSyntax

@[command_elab hydropusAst] def elabAst : Command.CommandElab
  | `(command| #hydropus ast box $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .astBox
  | `(command| #hydropus ast pure $t:hydropusTerm $[$w:hydropusWith]?) => runAction t w .astPure
  | _ => throwUnsupportedSyntax

end Hydropus
