import Hydropus.Config

/-!
# Loading the compiler

The compiler (`Hydropus/Backend.lean`) imports the proofs, Mathlib among them, and notations that change how Lean reads
ordinary programs: after `import Hydropus.Backend` a term like `insert 3 [2]` is a syntax error. So the commands do not import it.
`backend` loads it, once, into an environment of its own, and evaluates `Hydropus.answer` there.
-/

open Lean

namespace Hydropus

/-- The module with the compiler. -/
def backendModule : Name := `Hydropus.Backend

/-- The constants made by `initialize` that the compiler reads. If one is missing here, Lean stops with "cannot evaluate
`[init]` declaration". -/
def initialised : List Name := [`Erasure.valueOverrides, `Erasure.FromLCNF.erase_lcnf.init]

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

/-- The program that the elaborated term `e` is, for the front of the configuration. It must be closed and of type `Nat`. -/
def inputOf (c : Config) (e : Expr) : MetaM Input := do
  let ty ← instantiateMVars (← Meta.inferType e)
  unless ← Meta.isDefEq ty (mkConst ``Nat) do
    throwError "Hydropus compiles a value of type `Nat`, and this term has the type{indentExpr ty}\nCompile a function of it to `Nat`."
  if e.hasMVar || e.hasFVar || e.hasLevelParam then throwError "Hydropus compiles closed terms, and this term is not closed"
  match c.front with
  | .kernel => return .term e
  | .compiler =>
    if e.isConst then return .term e
    let e' ← Meta.mkAuxDefinitionFor (← mkFreshUserName `_hydropus) e
    return .term (mkConst e'.getAppFn.constName!)

end Hydropus
