import Hydropus.CorrectTotalRn
import Hydropus.ModelView
import NaturalModel.Er.Gen.MachAccTest

/-!
# The premises of `compile_correct_total_box` and `compile_correct_total_rn` on the programs of `tests/usage/Features.lean`

`featuresEnv` elaborates that file itself, not a copy. `surveyShard i n` computes for every `n`-th program, from the `i`-th on, the
premises of `compile_correct_total_box`, each with its first reason for a refusal and its time; `surveyShard i n true` also those that
only `compile_correct_total` has. The programs are those of the lines
`#guard NAME == VALUE`, and `axioms`.
-/

set_option autoImplicit false

namespace Hydropus.FeaturesClass

open Lean Erasure EraseProof NaturalModel.E4.Gen.Mach GenWalkBuildTest GenMachTest

/-- The text of the programs. -/
def text : String := include_str "../../tests/usage/Features.lean"

/-- The names of the programs, in the order of the file. -/
def programs : List Name :=
  ((text.splitOn "\n").filterMap fun l => match l.splitOn " " with
    | ["#guard", n, "==", _] => some (`Features ++ n.toName)
    | _ => none) ++ [`Features.axioms]

@[implemented_by enableInitializersExecution]
private opaque allowInitializers : BaseIO Unit

/-- The environment of `Features.lean`, which imports `Init` only. The file cannot be read in the present environment, where notations of
the proof libraries change `[]`. -/
def featuresEnv : IO Environment := do
  let ictx := Parser.mkInputContext text "Features.lean"
  let (_, ps, _) ← Parser.parseHeader ictx
  allowInitializers
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let st ← Elab.IO.processCommands ictx ps (Elab.Command.mkState (env.setMainModule `Features))
  let errs := st.commandState.messages.toList.filter (·.severity matches .error)
  unless errs.isEmpty do throw <| IO.userError s!"Features.lean: {← errs.mapM (·.toString)}"
  return st.commandState.env

/-- The fuels `k` of the class that are tried in turn: a budget of calls, a depth, and a larger budget (`SlowW.recSel`). The theorems hold
for every `k`. The budget goes first: with it the declarations are checked with lazy unfolding (`buildEnvL`), and the depth may not end. -/
def classFuels : List Nat := [EraseProof.ProgModel.SlowW.wOff + 3000, 300, EraseProof.ProgModel.SlowW.wOff + 30000]

/-- The reason why the class with the declarations of the view `v` refuses `s` at each of the fuels, or none. -/
def classRefusal (v : EnvView) (s : Middle.FrontProg.Closed.FrontSrc) : List Nat → Option String
  | .nil => some ""
  | k :: ks => match acceptK (opsKB k) k (classP v (classNames v s.cfg s.e)) s.view s.cfg s.e with
    | .ok _ => none
    | .error m => (classRefusal v s ks).map fun m' => s!"at {k}: {m}; {m'}"

/-- The optional λ□ passes at the settings of the command. -/
def box : Middle.Red.BoxOpts := ({} : Config).route.box

/-- The premises that only `compile_correct_total` has. -/
def premisesOld (u : Middle.Inline.Hyd.Prep.UserSource) : List (String × (Unit → Option String)) :=
  [("hcfg", fun _ => if (u.user.cfg.nat matches .machine) && (u.user.cfg.structural matches .unsafeRec) then none else some "other settings"),
   ("checksB", fun _ => ((checks none u).find? (!·.holds)).map fun c => s!"{c.name}: {c.detail}")]

/-- A premise: its name, and the reason if it does not hold. -/
def premises (v : EnvView) (s : Middle.FrontProg.Closed.FrontSrc) : List (String × (Unit → Option String)) :=
  [("inClass", fun _ => classRefusal v s classFuels),
   ("boxB", fun _ => if boxB s then none else some "false"),
   ("kernelPure", fun _ => match kernelPure box s with
      | .ok _ => none
      | .error r => some (toString r)),
   ("emit", fun _ => match kernelPure box s with
      | .error _ => some "no program"
      | .ok ds => match emit {} ds with
        | .ok _ => none
        | .error r => some (toString r))]

/-- The premises that `compile_correct_total_rn` has in place of `boxB`, `kernelPure` and `emit`. -/
def premisesRn (s : Middle.FrontProg.Closed.FrontSrc) : List (String × (Unit → Option String)) :=
  [("boxRB", fun _ => if boxRB s then none else some "false"),
   ("kernelPureR and emit", fun _ => match kernelPureR box s with
      | .error r => some (toString r)
      | .ok ds => match emit {} ds with
        | .ok _ => none
        | .error r => some (toString r))]

/-- The verdict on the program `n`: the premises that fail, those of `compile_correct_total_rn` apart, and the times in ms. -/
structure Verdict where
  name : Name
  /-- The premises of `compile_correct_total_box` that fail (with `full` those of `compile_correct_total` also). -/
  bad : Array String
  /-- The premises `premisesRn` that fail. -/
  badRn : Array String
  note : String
  times : Array String

/-- The class accepts the program. -/
def Verdict.inClass (v : Verdict) : Bool := !v.bad.any (·.startsWith "inClass")
/-- All premises of `compile_correct_total_box` hold. -/
def Verdict.box (v : Verdict) : Bool := v.bad.isEmpty
/-- All premises of `compile_correct_total_rn` hold. -/
def Verdict.rn (v : Verdict) : Bool := v.inClass && v.badRn.isEmpty

instance : ToString Verdict where
  toString v :=
    let res := if v.box then "ALL HOLD" else "NO; " ++ " | ".intercalate v.bad.toList
    let resRn := if v.rn then "ALL HOLD" else "NO; " ++ " | ".intercalate v.badRn.toList
    s!"{v.name}: {res}; with the pass: {resRn}{v.note} ({", ".intercalate v.times.toList} ms)"

/-- The source of a term, the view for the declarations of the model, and a note on declarations that could not be made. As `modelDecls` of the command, with
the note, and for the functions that the eraser reaches. The option `unfold` is 0: the class has its own check for well-founded recursion, so
a function that Lean's kernel does not compute stays as it is. The copies `f._repl` are declared in `replEnv`. -/
def classData (e : Lean.Expr) : Elab.TermElabM (Middle.Inline.Hyd.Prep.UserSource × EnvView × String) := do
  let c : Config := { unfold := 0 }
  let s := (← sourceOf c e).toUserSource.src
  let mut note := ""
  match collectDepsMachine s.view s.cfg s.e with
  | .error _ => note := " [no declarations]"
  | .ok decls => for d in decls do
      try
        -- the measure of a function is also that of its copy with replacements
        let f := match d.name with
          | .str g "_repl" => g
          | n => n
        unless ← NaturalModel.E4.Gen.WfGen.addWf f do
          if (preDef? s.view s.cfg d).isSome then discard <| Meta.getUnfoldEqnFor? d.name (nonRec := true)
      catch ex => note := note ++ s!" [{d.name}: {← ex.toMessageData.toString}]"
  let src ← sourceOf c e
  let u := src.toUserSource
  return (u, modelView (classView (EnvView.ofEnvironment (src.replEnv.getD (← getEnv))) u.src), note)

/-- The verdict on one program. -/
def survey (full : Bool) (n : Name) : Elab.TermElabM Verdict := do
  let (u, v, note) ← classData (.const n .nil)
  let s := u.src
  let mut ts := #[]
  let mut bads := #[]
  for l in [(if full then premisesOld u else .nil) ++ premises v s, premisesRn s] do
    let mut bad := #[]
    for (p, f) in l do
      let t ← IO.monoMsNow
      let r := f ()
      if let some m := r then bad := bad.push s!"{p}: {m}"
      ts := ts.push s!"{p} {(← IO.monoMsNow) - t}"
    bads := bads.push bad
  return ⟨n, bads[0]!, bads[1]!, note, ts⟩

/-- The programs `i`, `i + n`, `i + 2 n`, … . Each line goes out at once, so a run that is stopped keeps its results. -/
def surveyShard (i n : Nat) (full : Bool := false) : Elab.Command.CommandElabM Unit := do
  let env ← featuresEnv
  for (p, j) in programs.zipIdx do
    if j % n == i then
      unless env.contains p do throwError "{p}: not in Features.lean"
      let l ← Elab.Command.liftTermElabM <| withoutModifyingEnv do
        setEnv env
        try pure (toString (← survey full p)) catch ex => pure s!"{p}: NO; error: {← ex.toMessageData.toString}"
      IO.eprintln l

/-- The programs `ns` (names with spaces between them) of `Features.lean` satisfy all premises of `compile_correct_total_rn`; `box`:
those of `compile_correct_total_box` also. -/
def expectHold (box : Bool) (ns : String) : Elab.Command.CommandElabM Unit := do
  let env ← featuresEnv
  for n in ns.splitOn " " do
    let p := `Features ++ n.toName
    unless programs.contains p do throwError "{p}: not in Features.lean"
    let v ← Elab.Command.liftTermElabM <| withoutModifyingEnv do
      setEnv env
      survey false p
    unless v.rn && (v.box || !box) do throwError "{v}"

end Hydropus.FeaturesClass
