import Hydropus.FeaturesClass

/-!
# The time of each premise of the end theorems at a program

`surveyFiles files names` elaborates the files, one after the other in one environment (they may import only `Init` and each other), and
evaluates the premises of the end theorems at each program. Each line goes out as soon as it is known, so a run that is stopped keeps
its results. The conjuncts of `boxRB` are shown one by one.
-/

set_option autoImplicit false

namespace Hydropus.Survey

open Lean Erasure EraseProof NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest Hydropus.FeaturesClass

@[implemented_by enableInitializersExecution]
private opaque allowInitializers : BaseIO Unit

/-- The environment of `Init`. -/
def initEnv : IO Environment := do
  allowInitializers
  return (← importModules #[{ module := `Init }] {} (loadExts := true)).setMainModule `Survey

/-- `env` with the declarations of the text. -/
def addText (env : Environment) (text name : String) : IO Environment := do
  let ictx := Parser.mkInputContext text name
  let (_, ps, _) ← Parser.parseHeader ictx
  let st ← Elab.IO.processCommands ictx ps (Elab.Command.mkState env)
  let errs := st.commandState.messages.toList.filter (·.severity matches .error)
  unless errs.isEmpty do throw <| IO.userError s!"{name}: {← errs.mapM (·.toString)}"
  return st.commandState.env

/-- The environment of a text that imports `Init` only. -/
def textEnv (text name : String) : IO Environment := do addText (← initEnv) text name

/-- The environment of the files, elaborated in turn. -/
def filesEnv (files : List System.FilePath) : IO Environment := do
  files.foldlM (fun env f => do addText env (← IO.FS.readFile f) f.toString) (← initEnv)

/-- The conjuncts of `boxRB` at the λ□ program after the renaming. -/
def boxParts (L : Pipeline.Spec.LProg) : List (String × Bool) :=
  [("closed", closedn 0 L.2), ("bodies", NaturalModel.LBEvalFuel.bodiesClosedB L.1), ("wfix", LcnfProof.LBEnv.G0.wfix L.2),
   ("lenvWfix", LcnfProof.LBEnv.G0.lenvWfixB L.1), ("axNoBody", LcnfProof.PassB.N.axNoBodyB L.1),
   ("axResOK", LcnfProof.PassB.N.axResOKB L.1), ("rgood", Middle.LBoxNat.rgoodB L.1), ("noLimbs", Middle.LBoxNat.noLimbsProg L),
   ("inputCheck", LcnfProof.PassB.N.inputCheck L.1 L.2), ("opsDecl", Middle.EtaOps.opsDeclPB L)]

/-- One line with the time of the step. -/
def step (n : Name) (what : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow
  let r := f ()
  IO.eprintln s!"{n} | {what} | {r} | {(← IO.monoMsNow) - t} ms"

/-- The premises at one program. `old`: also `checksB`. `fuels`: those of the class. `eqs`: with the unfolding equations, which the class
needs. -/
def surveyOne (old : Bool) (n : Name) (fuels : List Nat := classFuels.drop 1) (eqs : Bool := true) : Elab.TermElabM Unit := do
  let e : Lean.Expr := .const n .nil
  let t ← IO.monoMsNow
  let note ← if !eqs then pure "left out" else
    try discard <| progM n cfgM; pure "ok" catch ex => pure s!"equations: {← ex.toMessageData.toString}"
  IO.eprintln s!"{n} | progM | {note} | {(← IO.monoMsNow) - t} ms"
  let t ← IO.monoMsNow
  let u := (← sourceOf {} e).toUserSource
  let s := u.src
  IO.eprintln s!"{n} | sourceOf | {s.names.length} declarations | {(← IO.monoMsNow) - t} ms"
  step n "front" fun _ => match Machine.NV.frontMDOf s.view s.cfg s.e with
    | .ok L => s!"ok, {L.1.length} entries"
    | .error r => s!"refused: {r.describe}"
  step n "boxB" fun _ => toString (boxB s)
  step n "boxRB" fun _ => match Machine.NV.frontMDOf s.view s.cfg s.e with
    | .error _ => "no program"
    | .ok L => let bad := (boxParts (rnOps L)).filter (!·.2)
               s!"{bad.isEmpty}; false: {bad.map (·.1)}; fresh {rnOkB L}"
  step n "kernelPure" fun _ => match kernelPure box s with | .ok ds => s!"ok, {ds.size}" | .error r => s!"refused: {r}"
  step n "kernelPureR+emit" fun _ => match kernelPureR box s >>= emit {} with
    | .ok o => s!"ok, big {o.big}"
    | .error r => s!"refused: {r}"
  if old then
    step n "frontEndB" fun _ => toString (Middle.ComposeK.Iface9.frontEndB s)
    step n "frontChecksCB" fun _ => toString (Middle.ComposeK.Iface15.frontChecksCB s)
    step n "sourceEnv" fun _ => match Middle.Inline.Hyd.sourceEnv none u with | .ok _ => "ok" | .error m => s!"refused: {m}"
  let v := classView (EnvView.ofEnvironment (← getEnv)) s
  let t ← IO.monoMsNow
  let ns := classNames v s.cfg s.e
  IO.eprintln s!"{n} | classNames | {ns.length} | {(← IO.monoMsNow) - t} ms"
  for k in fuels do
    let P := classP v ns
    step n s!"class environment at {k}" fun _ => match NaturalModel.E4.Gen.buildEnvQ k P.length P with
      | .ok _ => "ok"
      | .error m => s!"refused: {m}"
    let t ← IO.monoMsNow
    let r := acceptK (opsKB k) k P s.view s.cfg s.e
    let m := match r with | .ok _ => "ACCEPTED" | .error m => s!"refused: {m}"
    IO.eprintln s!"{n} | inClass at {k} | {m} | {(← IO.monoMsNow) - t} ms"
    if r matches .ok _ then return

/-- `surveyOne` at the programs `ns` of the files in the directory `dir`. The names in `files` and `ns` have spaces between them, since
the notations of the proof libraries change `[a, b]` in a file that imports this one. -/
def surveyFiles (dir files ns : String) (old : Bool := true) (fuels : List Nat := classFuels.drop 1) (eqs : Bool := true) : Elab.Command.CommandElabM Unit := do
  let env ← filesEnv ((files.splitOn " ").map fun f => (s!"{dir}/{f}.lean" : System.FilePath))
  for n in (ns.splitOn " ").map String.toName do
    unless env.contains n do throwError "{n}: not in the files"
    Elab.Command.liftTermElabM <| withoutModifyingEnv do
      setEnv env
      try surveyOne old n fuels eqs catch ex => IO.eprintln s!"{n} | error | {← ex.toMessageData.toString}"

end Hydropus.Survey
