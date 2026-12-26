import EraseProof.MachineEnv.Assembly
import Hydropus.Config
import LBoxEntry.RouteEq
import LcnfProof.PassBN.FuelS
import LeanToLambdaBox.FromLCNF
import Middle.ComposeK.Iface15.ChainC
import Middle.ComposeK.Iface15.Runs
import Middle.FrontProg.Closed.InstData
import Middle.Inline.Hyd.Driver
import Middle.LPure.Link.Box

/-!
# The compiler as one function, and the checks of its theorem

* `sourceOf c e`: the front source (`FrontSrc`) of a closed term `e : Nat`.
* `kernelPure`: the λpure program of the kernel front. It is `runKE 3`, which is the function `compileK4E 3` of the theorems
  (`Middle.ComposeK.Iface15.compileK4E_of_run`).
* `compile`: the λpure program and the text `Route.text`, for either front. With the front `.compiler` the program is that of
  `Middle.Inline.Hyd.lcnfPure`, the route of `lcnfVeirHyd_mode`, wherever this route gives a text.
* `checks fuel u`: the computed premises of `Middle.Inline.Hyd.Prep.prep_value`, each with the construct at which it fails. `u` is the
  user's program with the step to the source that is compiled. `Compiled.premises`: those of the theorem of the front. `Hydropus/Correct.lean` has the theorems.

A refusal (`Refusal`) names the step and the construct. The search for the construct is not part of any theorem: it runs only
when the compiler has refused the program.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.MachineEnv EraseProof.Machine.NV Middle.ComposeK.Iface15 Middle.ComposeK.Iface9

namespace Hydropus

/-- The options of the route from λpure to the text. -/
def Config.route (c : Config) : Middle.Inline.Hyd.Route :=
  if c.optimize then
    { inl := if c.inline then some {} else none, loops := c.loops, kind := if c.reuse then .br else .brd, natTag := c.tagNat }
  else { inl := none, loops := false, kind := .brd, natTag := false }

/-- The default options are those of `Middle.Inline.Hyd.leanVeirHyd_text`. -/
theorem Config.route_default : ({} : Config).route = {} := rfl

/-- The step that refuses a program, and the construct. -/
structure Refusal where
  /-- The step of the compiler, or the check of the theorem. -/
  step : String
  /-- What the step does not accept. -/
  construct : String
  deriving Repr, Inhabited

instance : ToString Refusal := ⟨fun r => s!"{r.step}: {r.construct}"⟩

/-- The rounds of the shrinking pass on λ□ (`n₀` in the theorems, which hold for every number). -/
def rounds : Nat := 3

/-! ## The source -/

/-- **The user's program and the front source of a term** (`Source.src`), by the function of the driver
(`Middle/Inline/Hyd/DriverFront.lean`): only the `Nat` operations of the run-time system are external, and in the front source a panic is
`default`. -/
def sourceOf (c : Config) (e : Lean.Expr) : MetaM RCBDriver.Source :=
  RCBDriver.sourceOf e RCBDriver.natExternView c.panicAsDefault

/-! ## The construct behind an error of the front -/

/-- The first declaration, breadth first from the constants of `e`, whose value the front does not read, with the way to it. -/
def findConstruct (s : FrontSrc) : Option (List Name × String) := Id.run do
  let cfg : ErasureConfig := { s.cfg with nat := .peano }
  if let .error err := exprConsts cfg s.e then return some (List.nil, err.describe)
  let mut seen : NameSet := {}
  let mut queue : Array (Name × List Name) := s.e.getUsedConstants.map fun n => (n, List.nil)
  let mut i := 0
  while h : i < queue.size do
    let (n, way) := queue[i]
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := s.view.find? n | continue
    if s.view.isExtern n then continue
    let way' := n :: way
    match ci with
    | .defnInfo d =>
      match exprConsts cfg d.value with
      | .error err => return some (way'.reverse, err.describe)
      | .ok cs => for c in cs do queue := queue.push (c, way')
    | .opaqueInfo _ => return some (way'.reverse, s!"`{n}` is opaque (`partial`, `unsafe` or `opaque`)")
    | .axiomInfo _ => return some (way'.reverse, s!"`{n}` is an axiom")
    | .quotInfo _ => return some (way'.reverse, s!"`{n}` belongs to quotient types")
    | _ => continue
  return none

/-- The way to a construct, for a message. -/
def showWay (way : List Name) : String :=
  if way.isEmpty then "in the term" else "in " ++ " → ".intercalate (way.map fun n => s!"`{n}`")

/-- The refusal of the kernel front, with the declaration where the construct is. -/
def frontRefusal (s : FrontSrc) (err : EraseError) : Refusal :=
  match findConstruct s with
  | some (way, what) => ⟨"front", s!"{what}, {showWay way}"⟩
  | none => ⟨"front", err.describe⟩

/-! ## From λ□ to λpure -/

/-- The first name whose check is false. -/
def firstFalse (l : List (String × Bool)) : Option String := (l.find? (!·.2)).map (·.1)

/-- The name of a constant of λ□, for a message. -/
def showKername (k : Kername) : String :=
  let rec path : ModPath → List String
    | .MPfile _ => List.nil
    | .MPdot p s => path p ++ List.cons s List.nil
  s!"`{".".intercalate (path k.1 ++ List.cons k.2 List.nil)}`"

/-- The constants without a definition that the program reaches and that are not operations of `Nat`. -/
def missingConstants (q : GlobalDeclarations × LBTerm) : List String :=
  (LcnfProof.PassB.reachable q.1 q.2).filterMap fun k => match lookupConst q.1 k with
    | some { cst_body := none } => if (LcnfProof.PassB.N.natOpOf k).isSome then none else some (showKername k)
    | _ => none

/-- The operations of `Nat` that the program reaches and for which the compiler has no code. -/
def missingOps (q : GlobalDeclarations × LBTerm) : List String :=
  (LcnfProof.PassB.reachable q.1 q.2).filterMap fun k => match lookupConst q.1 k with
    | some { cst_body := none } => match LcnfProof.PassB.N.natOpOf k with
      | some op => if E2E.NatW.goodW.contains op.name then none else some s!"`{op.name}`"
      | none => none
    | _ => none

/-- The step at which `tailK4` refuses the λ□ program `L`. -/
def tailRefusal (L : GlobalDeclarations × LBTerm) : Refusal :=
  match Middle.M4.m4Prog rounds L with
  | none => ⟨"λ□ passes", "the parameters of an inductive type cannot be removed"⟩
  | some q =>
    let consts := missingConstants q
    let ops := missingOps q
    if !consts.isEmpty then ⟨"λ□ to λpure", s!"no definition for {", ".intercalate consts} (an axiom, or an operation that " ++
      "Lean implements in C)"⟩
    else if !ops.isEmpty then ⟨"λ□ to λpure", s!"no code for the operation {", ".intercalate ops}"⟩
    else match firstFalse [("an operation of `Nat` without code (`opsB`)", LcnfProof.PassB.N.WfB.opsB q.1 q.2),
        ("a definition or a constructor that is too large (`sizeEB`)", LcnfProof.PassB.N.WfB.sizeEB q.1 q.2),
        ("the shape of a match (`fmtB`)", LcnfProof.PassB.N.WfB.fmtB q.1 q.2),
        ("a definition that calls itself other than by a fixpoint (`selfB`)", LcnfProof.PassB.N.WfB.selfB q.1 q.2)] with
    | some c => ⟨"λ□ to λpure", c⟩
    | none =>
      match LcnfProof.PassB.N.passBOut q.1 q.2 with
      | .error (.unsupported w) => ⟨"λ□ to λpure", w⟩
      | .error (.malformed w) => ⟨"λ□ to λpure", s!"malformed program: {w}"⟩
      | .ok _ => ⟨"λpure passes", "a check of the λpure program is false (`chainChecksB`)"⟩

/-- `etaOps` and the stages of `tailK4`, on a λ□ program. -/
def lboxToPure (L : GlobalDeclarations × LBTerm) : Except Refusal (Array (Decl .impure)) :=
  match RCBDriver.tailChecked L with
  | some ds => .ok ds
  | none => .error (tailRefusal (Middle.EtaOps.etaOps L))

/-- **The kernel front and the passes**: `runKE`, that is `compileK4E` of the theorems. -/
def kernelPure (s : FrontSrc) : Except Refusal (Array (Decl .impure)) :=
  match runKE rounds s with
  | some ds => .ok ds
  | none => match frontMDOf s.view s.cfg s.e with
    | .error err => .error (frontRefusal s err)
    | .ok L => .error (tailRefusal (Middle.EtaOps.etaOps L))

/-- Definitions, for the statistics. -/
def showDefs (l : List Name) : String := ", ".intercalate (l.map RCBDriver.showDef)

/-- What the statistics say about the source of the kernel front. -/
def sourceTrace (o : RCBDriver.Source) : Array String :=
  #[s!"lean_decls={o.src.names.length}", s!"panics_as_default={showDefs o.panics}", s!"panics_kept={showDefs o.kept}"]

/-- The λ□ program of a term by the front `.compiler`, with lines for the statistics. `e` is a constant. -/
def compilerBox (c : Config) (e : Lean.Expr) : CoreM (Except Refusal ((GlobalDeclarations × LBTerm) × Array String)) := do
  let some n := e.constName? | return .error ⟨"front", "with `front := .compiler` the program is a definition"⟩
  let log ← Core.getMessageLog
  try
    let (lenv, tb, done, dropped) ← (RCBDriver.lcnfFront n RCBDriver.natExternView c.panicAsDefault).run'
    return .ok ((lenv, tb), #[s!"from_kernel_terms={showDefs done}", s!"panics_as_default={showDefs dropped}"])
  catch ex => return .error ⟨"front", ← ex.toMessageData.toString⟩
  -- the front reports each operation of `Nat` that it leaves to the run-time system
  finally Core.setMessageLog log

/-- A compiled program. -/
structure Output where
  /-- The λpure program. -/
  pure : Array (Decl .impure)
  /-- **The text of the theorem**: `Route.text` at the options of the configuration. -/
  text : String

/-- The options with which the code generator accepts a program that it refuses at `c`, for a message. -/
def optionsThatWork (c : Config) (ds : Array (Decl .impure)) : Option String :=
  let tries : List (String × Config) := [("{ loops := false }", { c with loops := false }),
    ("{ reuse := false }", { c with reuse := false }), ("{ tagNat := false }", { c with tagNat := false }),
    ("{ inline := false }", { c with inline := false }), ("{ optimize := false }", { c with optimize := false })]
  (tries.find? fun (_, c') => (c'.route.text ds).toBool).map (·.1)

/-- From λpure to the text. -/
def emit (c : Config) (ds : Array (Decl .impure)) : Except Refusal Output :=
  match c.route.text ds with
  | .ok t => .ok ⟨ds, t⟩
  | .error m => .error ⟨"code generator", match optionsThatWork c ds with
    | some o => s!"{m}; it accepts it with the options `{o}`"
    | none => match RCBDriver.gateWhy c.route ds with
      | [] => m
      | why => s!"{m}: {"; ".intercalate why}"⟩

/-! ## The two fronts -/

/-- What a front gives for a term at a configuration. The later stages are computed when they are asked for. The last two fields say that
the text is made from the program that the theorem speaks about. -/
structure Compiled (c : Config) where
  /-- The λ□ program. -/
  box : GlobalDeclarations × LBTerm
  /-- The λpure program, or the step that refuses it. -/
  pure : Thunk (Except Refusal (Array (Decl .impure)))
  /-- The λpure program and its text. -/
  out : Thunk (Except Refusal Output)
  /-- For the kernel front, its source. -/
  source? : Option RCBDriver.Source := none
  /-- For the front `.compiler`: the run of the theorem's route whose program `pure` is, or why there is none. -/
  lcnf : Except String Middle.Inline.Hyd.LcnfProgram := .error "the front is `.kernel`"
  /-- Lines for the statistics. -/
  trace : Array String := #[]
  /-- The text is that of the source, by the functions of `compile_correct`. -/
  linkedK : ∀ s, source? = some s → out.get = kernelPure s.src >>= emit c := by exact fun _ h => nomatch h
  /-- The text is that of the program of the theorem's route. -/
  linked : ∀ P, lcnf = .ok P → out.get = emit c P.run.ds := by exact fun _ h => nomatch h

/-- The front `.kernel`. -/
def compileKernel (c : Config) (e : Lean.Expr) : CoreM (Except Refusal (Compiled c)) := do
  let o ← (sourceOf c e).run'
  match frontMDOf o.src.view o.src.cfg o.src.e with
  | .error err => return .error (frontRefusal o.src err)
  | .ok L =>
    let ds := Thunk.mk fun _ => kernelPure o.src
    return .ok { box := L, pure := ds, out := Thunk.mk fun _ => ds.get >>= emit c, source? := some o, trace := sourceTrace o
                 linkedK := fun _ h => by cases h; rfl }

/-- The route of the theorem `Middle.Inline.Hyd.lcnfVeirHyd_mode` for the constant `e`, if it gives a text. Otherwise the step
that fails. -/
def lcnfRoute (c : Config) (e : Lean.Expr) :
    CoreM (Except String ((P : Middle.Inline.Hyd.LcnfProgram) × {o : Output // emit c P.run.ds = .ok o})) := do
  let some n := e.constName? | return .error "the program is not a definition"
  let P ← try Middle.Inline.Hyd.lcnfProgram n (c.envFuel.getD 300)
    catch ex => pure (.error s!"Lean's compiler: {← ex.toMessageData.toString}")
  match P with
  | .error w => return .error w
  | .ok P => match h : emit c P.run.ds with
    | .ok o => return .ok ⟨P, o, h⟩
    | .error r => return .error s!"the text (`Route.text`): {r}"

/-- **The front `.compiler`.** The program is that of the theorem's route (`lcnfRoute`) wherever this route gives a text, so the text is
that of the theorem whether or not its hypotheses are computed (`compile_correct_compiler`, `Hydropus/Correct.lean`). Otherwise the
program is that of the eraser of the driver (`compilerBox`), and no theorem speaks about it. -/
def compileCompiler (c : Config) (e : Lean.Expr) : CoreM (Except Refusal (Compiled c)) := do
  match ← lcnfRoute c e with
  | .ok ⟨P, o, h⟩ =>
    return .ok { box := (P.run.lenv, P.run.main), pure := Thunk.pure (.ok P.run.ds), out := Thunk.pure (.ok o), lcnf := .ok P,
                 trace := #["lcnf_route=theorem"], linked := fun _ h' => by cases h'; exact h.symm }
  | .error w =>
    return (← compilerBox c e).map fun (L, tr) =>
      let ds := Thunk.mk fun _ => lboxToPure L
      { box := L, pure := ds, out := Thunk.mk fun _ => ds.get >>= emit c, lcnf := .error w, trace := tr.push s!"lcnf_route=eraser ({w})" }

/-- **The compiler**: a term over the environment, and a configuration. -/
def compile (c : Config) (e : Lean.Expr) : CoreM (Except Refusal (Compiled c)) :=
  match c.front with
  | .kernel => compileKernel c e
  | .compiler => compileCompiler c e

/-- The module of a λpure program, for the printer of LLVM IR. -/
def moduleOf (c : Config) (ds : Array (Decl .impure)) : Option PureVeir.Compiler.MModule :=
  (c.route.emit ds).map (·.C.module)

/-! ## The checks of the theorem -/

/-- The computed premises of the theorem, as one Boolean value: the check of the user's program `u.user` and of the step to `u.src`
(`Middle.Inline.Hyd.sourceEnv`), and the two checks of `u.src`. `fuel` is the option `envFuel`. -/
def checksB (fuel : Option Nat) (u : Middle.Inline.Hyd.Prep.UserSource) : Bool :=
  Middle.Inline.Hyd.sourceEnvB fuel u && frontEndB u.src && frontChecksCB u.src

/-- The premises with the two older checks of the environment, those of `Middle.Inline.Hyd.leanVeirHyd_text`. -/
def checksK1B (s : FrontSrc) : Bool :=
  k1EnvCheck 300 300 300 s && k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s &&
    frontEndB s && frontChecksCB s

/-- One check: its name in the theorem, whether it holds, and what is known about a failure. -/
structure Check where
  /-- The name of the function in the theorem. -/
  name : String
  /-- The result. -/
  holds : Bool
  /-- What fails. -/
  detail : String := ""

/-- The two computed premises that need no typed environment. They take milliseconds, so a command that writes code computes them for its
warning (`scope`, `Hydropus/Backend.lean`). -/
def frontChecks (s : FrontSrc) : List Check :=
  let ends := firstFalse [("a declaration that every program needs is missing (`collectMHypB`)", collectMHypB s.P s.view s.cfg),
    ("the type of a `casesOn` (`casesShapeB`)", Pipeline.Spec.casesShapeB s.P),
    ("the front refuses the program, or an axiom has no run-time function (`satSideFRB`)",
      Middle.ComposeK.Iface5.satSideFRB s.view s.cfg s.e)]
  let both : List Check := [⟨"frontEndB", frontEndB s, ends.getD ""⟩,
    ⟨"frontChecksCB", frontChecksCB s, "the fragment of terms that the proof of erasure covers"⟩]
  both

/-- **The three computed premises** of the theorem for the kernel front, one by one, with the construct at which one fails.
`checks_eq` (`Hydropus/Correct.lean`): all hold if and only if `checksB` is true. -/
def checks (fuel : Option Nat) (u : Middle.Inline.Hyd.Prep.UserSource) : List Check :=
  let env : Check := match Middle.Inline.Hyd.sourceEnv fuel u with
    | .ok _ => ⟨"prepCheckD", true, ""⟩
    | .error m => ⟨"prepCheckD", false, s!"the typed environment: {m}"⟩
  List.cons env (frontChecks u.src)

/-- What a step of `lcnfPure` or `LcnfPure.hyps` that fails means, for a message. `w` begins with the name of the step. -/
def lcnfWhy (w : String) : String :=
  let known : List (String × String) := [
    ("lcnfCheckT", "the LCNF program is outside the fragment of the theorem, or is not well typed"),
    ("lcnfCompile", "the translation from LCNF to λ□ refuses the program"),
    ("bridgeChk", "a literal, or a name, that the numbers of the run-time system do not allow"),
    ("m4Prog", "the λ□ passes: the parameters of an inductive type cannot be removed"),
    ("frontCheckS", "the λ□ program is not closed, or declares `Bool` or `Decidable` in another way"),
    ("natChecks", "the λ□ program has an operation without code, or one that is not applied to all its arguments"),
    ("passBOut", "λ□ to λpure"),
    ("natDeclB", "the declaration of `Nat` in the source"),
    ("wcheck", "the λpure program calls an operation without code"),
    ("adeqGen", "the typed environment of the kernel term"),
    ("frontCompile", "the kernel front refuses the term"),
    ("chk", "the check `klSimE`, which relates the output of Lean's compiler to the kernel term")]
  match known.find? fun k => w.startsWith k.1 with
  | some (_, m) => s!"{w} ({m})"
  | none => w

/-- **The premises of the theorem that a compiled program needs, computed**: nothing if they hold, or the first that fails.
For the front `.compiler` these are the hypotheses of `Middle.Inline.Hyd.lcnfVeirHyd_mode`. -/
def Compiled.premises {c : Config} (p : Compiled c) : Except String Unit :=
  match p.source? with
  | some o => match (checks c.envFuel o.toUserSource).find? (!·.holds) with
    | some k => .error s!"{k.name}: {k.detail}"
    | none => .ok ()
  | none => match p.lcnf with
    | .error w => .error (lcnfWhy w)
    | .ok P => match P.run.hyps with
      | .ok _ => .ok ()
      | .error w => .error (lcnfWhy w)

/-! ## Programs in λ□ -/

/-- The conjunct of `natChecks` that is false, after the λ□ passes. -/
def natChecksRefusal (p : GlobalDeclarations × LBTerm) : Option String := do
  let (g, t) ← Middle.LBoxNat.m4ProgK LBoxEntry.keepAll rounds p
  let cs : List (String × Bool) := [
    ("the main term is not closed (`closedn`)", closedn 0 t),
    ("the shape of a recursive function (`wfix`)", LcnfProof.LBEnv.G0.wfix t && LcnfProof.LBEnv.G0.lenvWfixB g),
    ("an operation of `Nat` that is not applied to all its arguments (`satT`, `satLB`)",
      LcnfProof.PassB.N.satT t && LcnfProof.PassB.N.satLB g),
    ("a definition is not closed (`bodiesClosedB`)", NaturalModel.LBEvalFuel.bodiesClosedB g),
    ("a definition has the name of an operation of the run-time system, such as `Nat.add` (`axNoBodyB`)",
      LcnfProof.PassB.N.axNoBodyB g),
    ("the inductive type of the result of an operation (`axResOKB`)", LcnfProof.PassB.N.axResOKB g),
    ("`inputCheck`", LcnfProof.PassB.N.inputCheck g t)]
  firstFalse cs

/-- A λ□ program from a file, through the verified reader and the checks of `LBoxEntry.lbox_veir_correct`: the λpure program. -/
def lboxFile (text : String) : Except Refusal ((GlobalDeclarations × LBTerm) × Array (Decl .impure)) :=
  match LBoxEntry.readLB text with
  | .error m =>
    let known := ["tVar", "tEvar", "tCoFix", "tLazy", "tForce", "primFloat", "primString", "primArray"]
    let bad := known.filter fun w => (text.splitOn ("(" ++ w)).length > 1
    .error ⟨"reader of λ□", if bad.isEmpty then (m.take 300).toString else s!"not supported: {", ".intercalate bad}"⟩
  | .ok p => match LBoxEntry.routeLB (2 ^ 40) rounds p with
    | .ok (ds, _) => .ok (p, ds)
    | .error err =>
      let axioms := p.1.filterMap fun (n, d) => match d with
        | .constantDecl ⟨none⟩ => some s!"`{n.2}`"
        | _ => none
      .error ⟨"λ□ route", if axioms.isEmpty then (natChecksRefusal p).getD (toString err)
        else s!"the program has axioms: {", ".intercalate axioms}"⟩

/-! ## Programs in λpure -/

/-- The result of a λpure file, for `Middle.LPure.Link.toHyd`. -/
def PureResult.res : PureResult → Middle.LPure.Link.Res
  | .value => .value
  | .unary => .unary
  | .apply n => .apply n

/-- The text is a λpure program of Peregrine (`peregrine lean-ir`), and not a λ□ program: the word after the first parenthesis. -/
def isPureText (text : String) : Bool := (((text.splitOn "(").drop 1).headD "").startsWith "impure_program"

/-- The builtins that the declarations call and for which the compiler has no code. -/
def badCalls (ds : Array (Decl .impure)) : List String :=
  ((ds.toList.flatMap Middle.LPure.Link.refsD).eraseDups.filter E2E.NatW.bad).map fun f => s!"`{f}`"

/-- A λpure program from a file: the reader, the translation `toHyd`, and the check `wcheck` of the builtins.
`Hydropus.pure_file_correct` is the theorem. -/
def pureFile (r : PureResult) (text : String) : Except Refusal (Array (Decl .impure)) :=
  match Middle.LPure.Link.readProg text with
  | .error m => .error ⟨"reader of λpure", (m.take 300).toString⟩
  | .ok p => match Middle.LPure.Link.toHyd p r.res with
    | .error m => .error ⟨"λpure program", m⟩
    | .ok ds =>
      if E2E.NatW.wcheck ds then .ok ds
      else .error ⟨"λpure program", match badCalls ds with
        | [] => "a declaration has a reserved name (`wcheck`)"
        | fs => s!"no code for the operation {", ".intercalate fs}"⟩

end Hydropus
