import Hydropus.Config
import Hydropus.Entry.Law
import Hydropus.Entry.Layout

/-!
# Loading the compiler

The compiler (`Hydropus/Backend.lean`) imports the proofs, Mathlib among them, and notations that change how Lean reads
ordinary programs: after `import Hydropus.Backend` a term like `insert 3 [2]` is a syntax error. So the commands do not import it.
`backend` loads it, once, into an environment of its own, and evaluates `Hydropus.answer` there, in Lean's interpreter. The shell tool
does not call `backend`: it contains `Hydropus.answer` as machine code (`HydropusNative.lean`).
-/

open Lean

namespace Hydropus

/-- The module with the compiler. -/
def backendModule : Name := `Hydropus.Backend

/-- The module with the equations for the functions on arrays, byte arrays and words. The compiler replaces functions in the environment of the user, which
has to contain it: `Hydropus/Command.lean` imports it, and the shell tool adds it to the imports of its input. -/
def equationsModule : Name := `Middle.Inline.Arr.Eqs

/-- The constants made by `initialize` that the compiler reads. If one is missing here, Lean stops with "cannot evaluate
`[init]` declaration". -/
def initialised : List Name := [`Erasure.valueOverrides, `Erasure.FromLCNF.erase_lcnf.init, `RCBDriver.Proofs.fullRef]

/-- The outcome of the one attempt to load the compiler. -/
initialize backendRef : IO.Ref (Option (Except String Backend)) ← IO.mkRef none

/-- Imports the compiler and evaluates the constant `Hydropus.answer`. Its type there is `Backend` of `Hydropus/Config.lean`:
both environments read the same compiled file of that module. -/
private unsafe def loadUnsafe : IO (Except String Backend) := do
  try
    -- Without `loadExts`: the extensions of the imported modules would be registered for the user's environment too, which
    -- has no state for them. So the constants made by `initialize` that the compiler uses are initialised one by one.
    let env ← importModules #[{ module := backendModule }] {} (leakEnv := true)
    for n in initialised do
      let some f := getInitFnNameFor? env n | throw <| IO.userError s!"{n} has no initialiser"
      -- an option can only be registered during an import
      withImporting <| runInit env {} n f
    runInit env {} `Middle.FrontProg.EqDef.etaCopyExt ``initNoCopies
    return env.evalConst Backend {} `Hydropus.answer
  catch ex => return .error (toString ex)

@[implemented_by loadUnsafe]
private opaque load : IO (Except String Backend)

/-- **The compiler**, loaded at the first use. -/
def backend : IO Backend := do
  let r ← match ← backendRef.get with
    | some r => pure r
    | none => do
      let r ← load
      backendRef.set (some r)
      pure r
  match r with
  | .ok b => return b
  | .error m => throw <| IO.userError s!"cannot load the compiler: {m}\nIf it is not built, run `lake build {backendModule}`."

/-! ## What both forms of the command share -/

private unsafe def evalConfigUnsafe (stx : Term) : Elab.TermElabM Config :=
  Elab.Term.evalTerm Config (mkConst ``Config) stx

@[implemented_by evalConfigUnsafe]
private opaque evalConfigImpl (stx : Term) : Elab.TermElabM Config

/-- The options that a term denotes, such as `{ front := .compiler }`. An error in the term, such as a field that does not
exist, stops the command: Lean itself reports it and goes on with a value. -/
def evalConfig (stx : Term) : Elab.TermElabM Config := do
  let before ← Core.getMessageLog
  Core.setMessageLog {}
  let failed ← IO.mkRef false
  let c ← try evalConfigImpl stx finally
    let new ← Core.getMessageLog
    failed.set new.hasErrors
    Core.setMessageLog (before ++ new)
  if ← failed.get then Elab.throwAbortCommand
  return c

/-- The type that the term has to have, for the option `io`. -/
def inputType (c : Config) : MetaM Expr := do
  let nat := mkConst ``Nat
  match c.io with
  | .none => return nat
  | .data => throwError "`io := .data` is no option: the command takes this mode by itself for a program with first-order types"
  | .function => return Expr.forallE `n nat nat .default
  | .program =>
    for n in [`Hydropus.IO.Prog, `Hydropus.IO.Prog.tree, `Hydropus.IO.kit] do
      unless (← getEnv).contains n do
        throwError "a program with input and output needs `import Hydropus.IO.Tree`: `{n}` is not found"
    return .app (mkConst `Hydropus.IO.Prog) nat

/-- The compiled term has these constants. The command `#hydropus` and the shell tool import their modules. -/
private def needEntry : MetaM Unit := do
  unless (← getEnv).contains ``Entry.entry && (← getEnv).contains ``IO.kit do
    throwError "a program with first-order types needs `import Hydropus.Entry.Val`: `{``Entry.entry}` is not found"

/-- The term with its metavariables, which must be closed. -/
private def closedTerm (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar || e.hasLevelParam then throwError "Hydropus compiles closed terms, and this term is not closed"
  return e

/-- With the option `checked` a program with arguments needs the proof that it reads the values which were written (`Hydropus/Entry/Law.lean`). -/
private def haveLaws : Except MessageData (List Name) → MetaM Unit
  | .ok _ => pure ()
  | .error m => throwError "no proof was found that the program reads its arguments correctly (option `checked`): {m}"

/-- The program that the elaborated term `e` is, for the front of the configuration. It must be closed. With an option `io` it must have the type `inputType c`; for a
program with input and output the compiled term is `Hydropus.IO.kit (Hydropus.IO.Prog.tree e)`. Without the option it is a number, or it has arguments
and a result of first-order types (`Hydropus/Entry/Types.lean`). -/
def inputOf (c : Config) (e : Expr) : MetaM Input := do
  let ty ← instantiateMVars (← Meta.inferType e)
  let want ← inputType c
  unless ← Meta.isDefEq ty want do
    match c.io with
    | .none =>
      needEntry
      match ← (Entry.programOf (← closedTerm e)).run' with
      | .ok p =>
        if c.checked then haveLaws (← (Entry.lawOf (← closedTerm e) p).run')
        return .data p.term p.sig.layout p.sig.args.length
      | .error m => throwError "Hydropus compiles programs with arguments and a result of first-order types, and this term has the type{indentExpr ty}\n{m}"
    | _ => throwError "the option `io` needs a term of the type{indentExpr want}\nand this term has the type{indentExpr ty}"
  let e ← closedTerm e
  let e := if c.io == .program then .app (mkConst `Hydropus.IO.kit) (.app (mkConst `Hydropus.IO.Prog.tree) e) else e
  match c.front with
  | .kernel => return .term e
  | .compiler =>
    if e.isConst then return .term e
    let e' ← Meta.mkAuxDefinitionFor (← mkFreshUserName `_hydropus) e
    return .term (mkConst e'.getAppFn.constName!)

/-- A library with the definitions `ns`, for `lib`. -/
def libraryInput (c : Config) (ns : List Name) : MetaM Input := do
  needEntry
  let es ← ns.mapM fun n => do closedTerm (← Meta.mkConstWithFreshMVarLevels n)
  match ← (Entry.libraryOf es).run' with
  | .error m => throwError "Hydropus compiles functions with arguments and a result of first-order types. {m}"
  | .ok (p, sigs) => match Entry.libraryLayout (ns.zip sigs) with
    | .ok l =>
      if c.checked then haveLaws (← (Entry.libraryLaws p (es.zip sigs)).run')
      return .data p.term l 0
    | .error m => throwError m

end Hydropus
