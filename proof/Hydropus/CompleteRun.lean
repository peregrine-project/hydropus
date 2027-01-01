import Hydropus.Guaranteed
import Hydropus.Survey

/-!
# Runs of `compileLean`

`runLean` runs `compileLean` (`Hydropus/Guaranteed.lean`) on constants of a file, beside the compiler without the checks.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Middle.FrontProg.Closed NaturalModel.E4.Gen.Mach

namespace Hydropus

/-- Runs `compileLean` on the constant `n`, beside the compiler without the checks, and compares the texts. The answer is the refusal, or
none. -/
def runLean (n : Name) : Elab.TermElabM (Option String) := do
  let e : Lean.Expr := .const n .nil
  -- the unfolding equations have to be in the environment before the view is taken
  try discard <| GenMachTest.progM n GenMachTest.cfgM catch _ => pure ()
  let s := (← sourceOf {} e).toUserSource.src
  let base := EnvView.ofEnvironment (← getEnv)
  let t₀ ← IO.monoMsNow
  let old := match kernelPure ({} : Config).route.box s >>= emit {} with
    | .ok o => some o.text
    | .error _ => none
  let t₁ ← IO.monoMsNow
  let r := compileLean base {} s
  let (ans, same) := match r with
    | .ok o => (none, some (old == some o.text))
    | .error r => (some (toString r), none)
  let t₂ ← IO.monoMsNow
  IO.eprintln s!"{n} | compiler: {if old.isSome then "ok" else "refused"}, {t₁ - t₀} ms | checked: {ans.getD "ok"}, {t₂ - t₁} ms | same text: {same}"
  -- `compileChecked_command`: the texts can differ only if an operation of the table keeps its Lean body
  let noBody := match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
    | .ok L => LcnfProof.PassB.N.axNoBodyB L.1
    | .error _ => true
  if same == some false && old.isSome && noBody then throwError "{n}: another text"
  return ans

/-- The programs `ns` that `early` refuses are refused by the class itself. -/
def earlySound (dir files ns : String) : Elab.Command.CommandElabM Unit := do
  let env ← Survey.filesEnv ((files.splitOn " ").map fun f => (s!"{dir}/{f}.lean" : System.FilePath))
  for n in (ns.splitOn " ").map String.toName do
    Elab.Command.liftTermElabM <| withoutModifyingEnv do
      setEnv env
      try discard <| GenMachTest.progM n GenMachTest.cfgM catch _ => pure ()
      let s := (← sourceOf {} (.const n .nil)).toUserSource.src
      let a := ClassInput.of (EnvView.ofEnvironment (← getEnv)) s
      let some m := early a s | throwError "{n}: not refused early"
      match classC a s with
      | .ok _ => throwError "{n}: the class accepts what `early` refuses: {m}"
      | .error m' => IO.eprintln s!"{n} | early: {m} | class: {m'}"

/-- `run` at the programs `ns` of the environment `env`. `want`: they are accepted (`some true`), refused (`some false`), or either. All programs
run; the error names each one with another verdict. -/
def verdictsIn (run : Name → Elab.TermElabM (Option String)) (env : Environment) (ns : String) (want : Option Bool) :
    Elab.Command.CommandElabM Unit := do
  let mut bad : Array String := #[]
  for n in (ns.splitOn " ").map String.toName do
    unless env.contains n do throwError "{n}: not in the files"
    let r ← Elab.Command.liftTermElabM <| withoutModifyingEnv do
      setEnv env
      run n
    if let some b := want then unless r.isNone == b do bad := bad.push s!"{n}: {r.getD "accepted"}"
  unless bad.isEmpty do throwError "{"\n".intercalate bad.toList}"

/-- `runLean` at the programs `ns` of the environment `env`, as `verdictsIn`. -/
def runIn (env : Environment) (ns : String) (want : Option Bool) : Elab.Command.CommandElabM Unit := verdictsIn runLean env ns want

/-- `runIn` for the files in `dir`. -/
def runLeans (dir files ns : String) (want : Option Bool) : Elab.Command.CommandElabM Unit := do
  runIn (← Survey.filesEnv ((files.splitOn " ").map fun f => (s!"{dir}/{f}.lean" : System.FilePath))) ns want

/-- The text of `tests/usage/CompletePrograms.lean`. -/
def borderText : String := include_str "../../tests/usage/CompletePrograms.lean"

/-- Its environment. -/
def borderEnv : IO Environment := Survey.textEnv borderText "CompletePrograms.lean"

end Hydropus
