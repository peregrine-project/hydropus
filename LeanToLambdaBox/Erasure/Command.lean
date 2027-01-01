import LeanToLambdaBox.Erasure
import LeanToLambdaBox.Erasure.Entry
import LeanToLambdaBox.Prim63
import LeanToLambdaBox.Erasure.ReduceInstances

/-!
# The `#erase` command

`#erase t [config c] [to "f"] [mli "g"]` elaborates `t`, erases it over the elaboration
environment, and writes the program to the file `f` and its inlining attributes to the file with
the extension `.inlinings` added to `f` (or logs them), and the OCaml signature of `t`'s type to `g`
(or logs it).
-/

open Lean

namespace Erasure

/-- **The erasure of the command**: `eraseEntry`, and the `Meta` path for a program that only the second closure of `collectDeps` admits and that the
pure path then does not erase. Before `collectDeps` had this second closure, such a program went to the `Meta` path. The step is here and not in
`route`: `erase_correct` is about every result of `eraseEntry` on a program that `collectDeps` admits, and says nothing about the `Meta` path. -/
def eraseOrMeta (view : EnvView) (cfg : ErasureConfig) (e : Expr) : CoreM (Program × List Kername) := do
  match route view cfg e with
  | .viaPure (.ok r) => pure r
  | .viaPure (.error _) =>
    if collectDepsWith false view cfg e matches .error (.outOfFragment _) then
      let r@(.untyped ds _, _) ← erase e cfg
      if let some k := dupKername ds then
        throwError "erasure failed: two declarations of the program have the kername {Serialize.to_sexpr k}"
      pure r
    else eraseEntry view cfg e
  | .viaMeta => eraseEntry view cfg e

syntax (name := erasestx) "#erase" ppSpace term (ppSpace "config" term)? (ppSpace "to" ppSpace str)? (ppSpace "mli" ppSpace str)?: command

@[command_elab erasestx]
def eraseElab: Elab.Command.CommandElab
  | `(command| #erase $t:term $[config $cfg?:term]? $[to $path?:str]? $[mli $mli?:str]?) => Elab.Command.liftTermElabM do
    let e: Expr ← Elab.Term.elabTerm t (expectedType? := .none)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e

    let cfg: ErasureConfig ← match cfg? with
    | .none => pure {}
    | .some cfg => unsafe Elab.Term.evalTerm ErasureConfig (.const ``Erasure.ErasureConfig []) cfg

    let view ← if erase.reduceInstances.get (← getOptions) then do
        let (m, n, failed) ← reducedValues e (erase.unfoldMatchers.get (← getOptions)) (erase.ifsAsCases.get (← getOptions))
        logInfo m!"erase.reduceInstances: {m.size} of {n} reachable definitions reduced; kernel check failed for {failed.length}: {failed.take 10}"
        valueOverrides.set m
        pure (EnvView.withValues (← getEnv) m)
      else do valueOverrides.set {}; pure (EnvView.ofEnvironment (← getEnv))
    let (p, inls) ← try eraseOrMeta view cfg e finally valueOverrides.set {}
    let p := if cfg.realize == .prim63 then Prim63.realizeProgram p else p
    let s: String := p |> Serialize.to_sexpr |>.toString
    -- logInfo s!"{repr p}"
    match path? with
    | .some path => do
        IO.FS.writeFile path.getString s
    | .none => logInfo s

    let c: AttributesConfig := { inlinings := inls, constRemappings := [], indRemappings := [], cstrReorders := [], customAttributes := [] }
    let c_s := c |> Serialize.to_sexpr |>.toString
    match path? with
    | .some path => do
        IO.FS.writeFile (path.getString ++ ".inlinings") c_s
    | .none => logInfo c_s

    let ty: Expr ← Meta.inferType e
    let mlistr ← gen_mli ty
    match mli? with
    | .none => logInfo mlistr
    | .some mlipath => IO.FS.writeFile mlipath.getString mlistr

  | _ => Elab.throwUnsupportedSyntax

end Erasure
