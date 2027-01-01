import EraseProof.MachineEnv.Assembly
import Hydropus.ArrayKernel
import Hydropus.Config
import Hydropus.Limit
import Hydropus.SparseView
import Hydropus.StrView
import LBoxEntry.Number
import LBoxEntry.RouteEq
import LcnfProof.PassBN.FuelS
import LeanToLambdaBox.FromLCNF
import Middle.ComposeK.Iface15.ChainC
import Middle.ComposeK.Iface15.Runs
import Middle.ComposeK.NestFront.Cast
import Middle.ComposeK.NestFront.Code
import Middle.ComposeK.NestFront.Front
import Middle.ComposeK.NestFront.Source
import Middle.ComposeK.NestFront.Runs
import Middle.ComposeK.NestFront.Trace
import Middle.FrontProg.Closed.InstData
import Middle.Inline.Checks.Fast
import Middle.Inline.Hyd.Driver
import Middle.Inline.Hyd.Fast.Big
import Middle.Inline.Hyd.LcnfEta
import Middle.Inline.Hyd.LcnfThms
import Middle.Inline.Hyd.StatementSource
import Middle.Inline.Hyd.TypedValue
import Middle.Inline.Hyd.Words
import Middle.LPure.Link.Box
import Middle.LcnfCert.CsimpGen

/-!
# The compiler as one function, and the checks of its theorem

* `sourceOf c e`: the front source (`FrontSrc`) of a closed term `e : Nat`.
* `kernelPure`: the λpure program of the kernel front. It is `runKE 3`, which is the function `compileK4E 3` of the theorems
  (`Middle.ComposeK.Iface15.compileK4E_of_run`), with the stage `Middle.Word.stageFor` for a program with machine words.
* `compile`: the λpure program and the text of `emit` (`textT` or `Route.text`), for either front. With the front `.compiler` the program is that of
  `Middle.Inline.Hyd.lcnfPure`, the route of `lcnfVeirHyd_related`, wherever this route gives a text.
* `checks fuel u`: the computed premises of `Middle.Inline.Hyd.Prep.prep_value`, each with the construct at which it fails. `u` is the
  user's program with the step to the source that is compiled. `Compiled.premises`: those of the theorem of the front. `Hydropus/Correct.lean` has the theorems.

## The order of the steps on the source of the kernel front

1. **Replacements** by a theorem `@f = @g` (`@[csimp]`, `@[hydropus_impl]`; option `replace`).
2. **Unfoldings**: a function that Lean's kernel does not compute becomes `N` unfoldings of its equation (option `unfold`). This is a replacement too, with a
   proof made here (`Middle/Inline/Hyd/Unfold.lean`), and both are made in one pass (`Repl.replace`), so one equation covers them.
3. **Preparation**: panics become `default`, `@[macro_inline]` functions are unfolded, scripts of default proofs and messages are axioms
   (`RCBDriver.sourceAt`). The new values are equal to the old ones by definition.
4. **Own names** for the operations on machine words (`RCBDriver.wordStep`). It renames the whole source, so it comes last.

`sourceOf` does 1 to 4, and the theorem is `compile_correct`, or `_replaced`, `_words`, `_words_replaced` for a source with step 1 or 2, with step 4, or with both.

**Nested inductive types** (`compileNested`) are no step in this chain: the typed environment has none, so no source with them passes 1 to 4. Such a program is
compiled from the source after step 3 alone, and its translation to a program without nested types occurs only in the check of `compile_correct_nested`.
So these combinations have no theorem: a nested type with replacements or unfoldings (the program is compiled without them, and `validate` says so; a function
whose recursion has no value in the theorem's semantics has none here either), and a nested type with machine words.

A refusal (`Refusal`) names the step and the construct. The search for the construct is not part of any theorem: it runs only
when the compiler has refused the program.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.MachineEnv EraseProof.Machine.NV Middle.ComposeK.Iface15 Middle.ComposeK.Iface9
open Middle.Inline.Hyd.Fast (Cores coresOf textC partOrC)
open Middle.Inline.Checks (textT textWholeT textTC textWholeTC)

namespace Hydropus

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
`default`. A function with a theorem that it is equal to a faster one is replaced (`Middle/Inline/Hyd/Repl.lean`), unless the option `replace` is
false. A function that Lean's kernel does not compute has `c.unfold` unfoldings of its body as its value (`Middle/Inline/Hyd/Unfold.lean`). In a program with
machine words the operations on them have their Lean definitions, under new names (`RCBDriver.sourceW`). The equations of the route for programs with
primitive types are not used (`isPrimEq`).

If the front refuses this source for a string literal, and accepts it with each literal as `String.ofList` of its characters (`expandView`, `StrView.lean`), the source is
the one with the characters. Lean's kernel reads a literal in this way, so the terms are equal by definition. Every other program keeps its source. If the λ□ program has
a literal, its source has no replacements and unfoldings: the program goes to the route for byte arrays, which makes its own source (`ArrayKernel.primRoute`), and the
search for replacements in the library of strings takes minutes. The sparse case distinctions of this source have the values of `SparseView.lean`: the class refuses the decoder
of UTF-8 with Lean's values. -/
def sourceOf (c : Config) (e : Lean.Expr) : MetaM RCBDriver.Source := do
  let env ← getEnv
  let make (c : Config) (e : Lean.Expr) (viewOf : EnvView → EnvView) : MetaM RCBDriver.Source :=
    RCBDriver.sourceW e viewOf c.panicAsDefault (repls := c.replace) (unfold := c.unfold) (stay := isPrimEq env)
  let front (o : RCBDriver.Source) := frontMDOf o.src.view o.src.cfg o.src.e
  let o ← make c e RCBDriver.natExternView
  match front o with
  | .error (.outOfFragment "string literal") =>
    let tab := sparseTable env o.src.names
    let chars (c : Config) := withCurrHeartbeats <| make c (expand e) fun v => expandView (sparseView tab (RCBDriver.natExternView v))
    let o₁ ← chars { c with replace := false, unfold := 0 }
    match front o₁ with
    | .error _ => return o
    | .ok q =>
      if q.1.any (·.1 == toKername ``String.ofList) || (!c.replace && c.unfold == 0) then return o₁
      -- the literals are in types and proofs only
      let o₂ ← chars c
      return if front o₂ matches .ok _ then o₂ else o₁
  | _ => return o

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

/-- The function that Lean runs for the definition `f` by the attribute `@[implemented_by]`. None for a `T.ctorIdx` that Lean generates. -/
def target? (env : Environment) (f : Name) : Option Name :=
  match Compiler.getImplementedBy? env f, env.find? f with
  | some g, some (.defnInfo d) => if genCtorIdx (EnvView.ofEnvironment env) d then none else some g
  | _, _ => none

/-- The refusal of the kernel front, with the declaration where the construct is. If the way to it passes through a function that has an
`@[implemented_by]` target (`target`), the refusal says that the Lean definition is compiled. -/
def frontRefusal (s : FrontSrc) (err : EraseError) (target : Name → Option Name := fun _ => none) : Refusal :=
  match findConstruct s with
  | some (way, what) =>
    let why := (way.findSome? fun f => (target f).map fun g => s!". `{f}` is compiled from its Lean definition: no theorem says that \
      its `@[implemented_by]` target `{g}` is equal to it").getD ""
    ⟨"front", s!"{what}, {showWay way}{why}"⟩
  | none => ⟨"front", err.describe⟩

/-- **The functions of the λ□ program `L` that are compiled from their Lean definitions although Lean runs another function**, with
this function. -/
def logicalDefs (env : Environment) (s : FrontSrc) (L : GlobalDeclarations × LBTerm) : List (Name × Name) :=
  let used : Std.HashSet Kername := .ofList ((RCBDriver.tidy L.1 L.2).map (·.1))
  s.names.filterMap fun f => if used.contains (toKername f) then (target? env f).map (f, ·) else none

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

/-- The name of which `k` is the kername, for a name without special characters. For messages. -/
def nameOfKername (k : Kername) : Name :=
  let rec path : ModPath → Name
    | .MPfile _ => .anonymous
    | .MPdot p s => .str (path p) s
  .str (path k.1) k.2

/-- The refusal `r` of the program `L` with the reason why the `@[extern]` constants without a definition in it are not compiled as Lean
defines them (`RCBDriver.ExternRule`). -/
def withExternReasons (env : Environment) (L : GlobalDeclarations × LBTerm) (r : Refusal) : Refusal :=
  match RCBDriver.ExternRule.reasons env ((RCBDriver.missing (RCBDriver.tidy L.1 L.2)).map nameOfKername) with
  | [] => r
  | ws => { r with construct := s!"{r.construct}; {"; ".intercalate ws}" }

/-- The operations of `Nat` that the program reaches and for which the compiler has no code. -/
def missingOps (q : GlobalDeclarations × LBTerm) : List String :=
  (LcnfProof.PassB.reachable q.1 q.2).filterMap fun k => match lookupConst q.1 k with
    | some { cst_body := none } => match LcnfProof.PassB.N.natOpOf k with
      | some op => if E2E.NatW.goodW.contains op.name then none else some s!"`{op.name}`"
      | none => none
    | _ => none

/-- The step at which `tailK4` with the optional λ□ passes `box` refuses the λ□ program `L`. -/
def tailRefusal (box : Middle.Red.BoxOpts) (L : GlobalDeclarations × LBTerm) : Refusal :=
  match Middle.Red.boxRun box rounds (Middle.Unrec.unrecProg rounds L) with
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

/-- `tailRefusal`, and whether the program without the optional λ□ passes is accepted, for a message. `f` is the stage before the tail. -/
def tailRefusalHint (box : Middle.Red.BoxOpts) (L : GlobalDeclarations × LBTerm)
    (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm := id) : Refusal :=
  let L := f (Middle.EtaOps.etaOps L)
  let r := tailRefusal box L
  if box != .off && (Middle.Inline.Hyd.Fast.tailRun rounds .off L).isSome then
    { r with construct := s!"{r.construct}; the compiler accepts the program with the options `\{ without := {Middle.Red.boxPasses.map (·.1.quote)} }`" }
  else r

/-- `etaOps` and the stages of `tailK4`, on a λ□ program. -/
def lboxToPure (box : Middle.Red.BoxOpts) (L : GlobalDeclarations × LBTerm) : Except Refusal (Array (Decl .impure)) :=
  match RCBDriver.tailChecked L box with
  | some ds => .ok ds
  | none => .error (tailRefusalHint box L)

/-- **The kernel front and the passes**: `runKE`, that is `compileK4E` of the theorems (`Middle.Word.runKS_id`), with the optional λ□ passes `box`, and
for a program with machine words `compileKS` with the stage of the source. The command does not give `st`; the theorems hold for every stage. -/
def kernelPure (box : Middle.Red.BoxOpts) (s : FrontSrc) (st : Middle.Word.Stage := Middle.Word.stageFor s) :
    Except Refusal (Array (Decl .impure)) :=
  match Middle.Word.runKS st rounds s box with
  | some ds => .ok ds
  | none => match frontMDOf s.view s.cfg s.e with
    | .error err => .error (frontRefusal s err)
    | .ok L => .error (tailRefusalHint box L st.f)

/-- **The λpure program of a source with nested types**: `boxN`, `etaOps` and the stages of `tailK4`, with the optional λ□ passes `box`. -/
def nestedPure (box : Middle.Red.BoxOpts) (s : FrontSrc) : Except Refusal (Array (Decl .impure)) :=
  match Middle.NestFront.boxN s with
  | .error err => .error ⟨"front", err.describe⟩
  | .ok L => lboxToPure box L

theorem nestedPure_eq {box : Middle.Red.BoxOpts} {s : FrontSrc} {L : GlobalDeclarations × LBTerm} (h : Middle.NestFront.boxN s = .ok L) :
    nestedPure box s = lboxToPure box L := by
  unfold nestedPure
  rw [h]

/-- Definitions, for the statistics. -/
def showDefs (l : List Name) : String := ", ".intercalate (l.map RCBDriver.showDef)

/-- What the statistics say about the source of the kernel front. -/
def sourceTrace (o : RCBDriver.Source) : Array String :=
  #[s!"lean_decls={o.src.names.length}", s!"panics_as_default={showDefs o.panics}", s!"panics_kept={showDefs o.kept}",
    s!"replaced={", ".intercalate (o.replaced.map fun (f, g) => s!"`{f}` by `{g}`")}"] ++
    if o.words.isEmpty then #[] else #[s!"words={showDefs o.words}"]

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
  /-- **The text of the theorem** at the options of the configuration: `textT`, `textWholeT`, or the part of the module of `Route.text` that a
  run can reach (`Route.partOr`). -/
  text : String
  /-- The module has its own functions for numbers of `2^63` or more: the text is that of `textT`, or that of `textWholeT`, and VeIR's own parser gives the
  module back from it (`emit_reads`). -/
  big : Bool := false
  /-- The text is that of the whole module with its own number functions (`textWholeT`), not of the part that a run of the entry can reach: for a
  driver, which calls other functions of the module too (option `io`). -/
  whole : Bool := false
  /-- Why it is not the module for numbers of any size, although the option `numbers` asks for that one. For messages only. -/
  why : Option String := none

/-- The options with which the code generator accepts a program that it refuses at `c`, for a message. `d` are the programs of `coresOf` at `c`. The
options `loops` and `tagNat` do not change them. -/
def optionsThatWork (c : Config) (ds : Array (Decl .impure)) (d : Cores) : Option String :=
  let same (c' : Config) : Unit → Bool := fun _ => (textC c'.route d).toBool
  let other (c' : Config) : Unit → Bool := fun _ => (c'.route.text ds).toBool
  let plain : Config := { c with reuse := false }
  let tries : List (String × (Unit → Bool)) := [("{ loops := false }", same { c with loops := false }),
    ("{ reuse := false }", fun _ => (textC plain.route (d.withKind plain.route.kind)).toBool),
    ("{ tagNat := false }", same { c with tagNat := false }),
    ("{ inline := false }", other { c with inline := false }), ("{ optimize := false }", other { c with optimize := false })]
  (tries.find? fun (_, works) => works ()).map (·.1)

/-- The refusal of the code generator with the message `m`. `d` are the programs of `coresOf` at `c`. -/
def codeRefusal (c : Config) (ds : Array (Decl .impure)) (d : Cores) (m : String) : Refusal :=
  ⟨"code generator", match optionsThatWork c ds d with
    | some o => s!"{m}; it accepts it with the options `{o}`"
    | none => match RCBDriver.gateWhy c.route ds with
      | [] => m
      | why => s!"{m}: {"; ".intercalate why}"⟩

/-- From λpure to the text of the module that calls Lean's functions for numbers of `2^63` or more: the part that a run can reach of the module of
`Route.text` (`textC_eq`, `partOrC_eq`). -/
def emitSmall (c : Config) (ds : Array (Decl .impure)) (d : Cores) (why : Option String := none) : Except String Output :=
  match textC c.route d with
  | .ok t => .ok { pure := ds, text := partOrC c.route d t, why }
  | .error m => .error m

/-- `emitSmall` with one gate and one build of each module (`textPartC`). -/
def emitSmallF (c : Config) (ds : Array (Decl .impure)) (d : Cores) (why : Option String := none) : Except String Output :=
  match Middle.Inline.Hyd.Fast.textPartC c.route d with
  | .ok t => .ok { pure := ds, text := t, why }
  | .error m => .error m

@[csimp] theorem emitSmall_csimp : @emitSmall = @emitSmallF := by
  funext c ds d why
  unfold emitSmall emitSmallF
  rw [Middle.Inline.Hyd.Fast.textPartC_eq]
  cases textC c.route d <;> rfl

/-- Why the module with its own number functions is not written, if VeIR's parser refuses its text. -/
def notRead : String := "VeIR's parser does not give the module with its own number functions back from its text (`veirReads`)"

/-- The text of the module with its own functions for numbers of any size, `textT` (`textTC_ok`), or, if a check of this module fails, VeIR's own parser does
not give the module back from the text, or the option `numbers` asks for it, that of `emitSmall`. `d` are the programs of `coresOf` at `c`: both texts start
from them. With the option `io` the text is that of the whole module, `textWholeT` (`textWholeTC_ok`). No theorem has the answer of VeIR's parser as a
premise: `emit_reads` states it. -/
def emitWith (c : Config) (ds : Array (Decl .impure)) (d : Cores) : Except String Output :=
  if c.numbers = .any then
    if c.io = .none then
      match textTC c.route d with
      | .ok (t, true) => .ok { pure := ds, text := t, big := true }
      | .ok (_, false) => emitSmall c ds d (some notRead)
      | .error m => emitSmall c ds d (some m)
    else
      match textWholeTC c.route d with
      | .ok (t, true) => .ok { pure := ds, text := t, big := true, whole := true }
      | .ok (_, false) => emitSmall c ds d (some notRead)
      | .error m => emitSmall c ds d (some m)
  else emitSmall c ds d

/-- **From λpure to the text** (`emitWith`). -/
def emit (c : Config) (ds : Array (Decl .impure)) : Except Refusal Output :=
  let d := coresOf c.route ds
  match emitWith c ds d with
  | .ok o => .ok o
  | .error m => .error (codeRefusal c ds d m)

/-! ## The options for a program from a file -/

/-- **The options `c` with `copyprop` as the only pass on λpure.** The code generator accepts every program of the fronts at these options, up to the bounds that `validate`
prints and what `emitFile_front` (`Middle/Inline/Accept/BigFront.lean`) asks of the text. -/
def Config.onlyCopies (c : Config) : Config :=
  { c with inline := false, borrowLast := false,
           without := List.cons Middle.Inline.Passes.trap.name (c.without.filter (· != Middle.Inline.Accept.copyprop.name)) }

/-- **The options `c` with `copyprop` and `kernels` as the only passes on λpure**, where `c` has the pass `kernels`. -/
def Config.onlyKernels (c : Config) : Config :=
  { c with borrowLast := false,
           without := ((c.route.allItems.flatMap (·.names)).filter fun n => n != Middle.Inline.Passes.kernels.name) ++ c.without |>.filter
             (· != Middle.Inline.Accept.copyprop.name) }

/-- The program names one of the two kernels, and the options `c` have the pass that replaces them. -/
def Config.needsKernels (c : Config) (ds : Array (Decl .impure)) : Bool :=
  c.optimize && c.inline && !c.without.contains Middle.Inline.Passes.kernels.name && !Middle.Inline.Passes.freeDs ds

/-- **`emit` for a program from a file**, with the options that it takes: `c`, or if the code generator refuses the program at `c`, then `c` with `reuse := false`,
or for a program that calls a kernel `c.onlyKernels`, or `c.onlyCopies`. `emitFile_ok` (`Hydropus/Correct.lean`): the result is that of `emit` at these options. -/
def emitFile (c : Config) (ds : Array (Decl .impure)) : Except Refusal (Config × Output) :=
  let d := coresOf c.route ds
  match emitWith c ds d with
  | .ok o => .ok (c, o)
  | .error m =>
    let copies : Unit → Except Refusal (Config × Output) := fun _ => match emitWith c.onlyCopies ds (coresOf c.onlyCopies.route ds) with
      | .ok o => .ok (c.onlyCopies, o)
      | .error _ => .error (codeRefusal c ds d m)
    let last : Unit → Except Refusal (Config × Output) := fun _ =>
      if c.needsKernels ds then
        match emitWith c.onlyKernels ds (coresOf c.onlyKernels.route ds) with
        | .ok o => .ok (c.onlyKernels, o)
        | .error _ => copies ()
      else copies ()
    let c' := { c with reuse := false }
    if c.reuse && c.optimize then
      match emitWith c' ds (d.withKind c'.route.kind) with
      | .ok o => .ok (c', o)
      | .error _ => last ()
    else last ()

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
  /-- The operations on machine words that the program has through their Lean definitions. -/
  words : List Name := []
  /-- For the front `.compiler`: the run of the theorem's route whose program `pure` is, or why there is none. -/
  lcnf : Except String Middle.Inline.Hyd.LcnfProgram := .error "the front is `.kernel`"
  /-- For the kernel front, the functions whose `@[implemented_by]` target is not used, with the target (`logicalDefs`). -/
  logical : List (Name × Name) := List.nil
  /-- For the front `.compiler`, the functions whose `@[implemented_by]` target is compiled although no theorem says that it is equal
  (`unprovedTargets`). -/
  unproved : List (Name × Name) := List.nil
  /-- For the kernel front at a program that the front of `compile_correct` refuses and the eraser translates, the source that was compiled
  (`compileNested`). -/
  nested? : Option FrontSrc := none
  /-- Why the front of `compile_correct` refuses the program of `nested?`. -/
  refusal : String := ""
  /-- The opaque constants of `nested?` that have their code in it (`Middle.NestFront.codeView`). If there is one, no theorem speaks about the program. -/
  code : List Name := List.nil
  /-- Lines for the statistics. -/
  trace : Array String := #[]
  /-- The text is that of the source, by the functions of `compile_correct`. -/
  linkedK : ∀ s, source? = some s → out.get = kernelPure c.route.box s.src >>= emit c := by exact fun _ h => nomatch h
  /-- The text is that of the source `nested?`, by the functions of `compile_correct_nested`. -/
  linkedN : ∀ s, nested? = some s → out.get = nestedPure c.route.box s >>= emit c := by exact fun _ h => nomatch h
  /-- The text is that of the program of the theorem's route. -/
  linked : ∀ P, lcnf = .ok P → out.get = emit c P.run.ds := by exact fun _ h => nomatch h

open Middle.NestFront (looseSource? refusedLoose nestedTypes codeView codeNames)

/-- The nested types for which `compile_correct_nested` can speak about the program with the source `s`. -/
def Compiled.nestedTypes {c : Config} (p : Compiled c) (s : FrontSrc) : List Name :=
  if p.code.isEmpty then Middle.NestFront.nestedTypes s else List.nil

theorem thunk_bind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) : (Thunk.mk fun _ => (Thunk.mk fun _ => x).get >>= f).get = x >>= f := rfl

/-- What the front gives for the source `s` and the λ□ program `L`; `why` is the reason for which the front of `compile_correct` refuses `s`. -/
def Compiled.ofNested (c : Config) {s : FrontSrc} {L : GlobalDeclarations × LBTerm} (h : Middle.NestFront.boxN s = .ok L) (why : String)
    (code : List Name) (trace : Array String) : Compiled c :=
  let ds := Thunk.mk fun _ => lboxToPure c.route.box L
  { box := L, pure := ds, out := Thunk.mk fun _ => ds.get >>= emit c, nested? := some s, refusal := why, code, trace
    lcnf := .error why
    linkedN := by
      intro s' h'
      obtain rfl := Option.some.inj h'
      rw [nestedPure_eq h]
      exact thunk_bind _ _
    linked := by
      intro P h'
      exact nomatch h' }

/-- **The front `.kernel` for a program that the front of `compile_correct` refuses and the eraser translates** (`Middle/ComposeK/NestFront/Test.lean`):
nothing for any other program. If the reason is a nested inductive type, the theorem is `compile_correct_nested` and its computed premises are
`nestedChecks`; for another reason (`Compiled.refusal`) no theorem speaks about the program, and `validate` says so. The source is that of
`RCBDriver.sourceOf`, without replacements, unfoldings and own names for machine words: the theorem has no step for them. In it each call of a recursive
function has all its arguments (`saturate`), if Lean's kernel accepts that. If the eraser refuses the source too, it is made again with the code of the opaque
constants (`codeView`), and then no theorem speaks about the program (`Compiled.code`). Without nested types the declarations are those that the eraser reads and all that the
program reaches in Lean's kernel: the eraser unfolds a function that returns a type by its kernel value. -/
def compileNested (c : Config) (e : Lean.Expr) : MetaM (Option (Except Refusal (Compiled c))) := do
  let env ← getEnv
  let o ← withCurrHeartbeats <| RCBDriver.sourceOf e RCBDriver.natExternView c.panicAsDefault
  let some (o, s₀, err₀, code) ← (do
      if let some (s, err) := looseSource? o.src then return some (o, s, err, List.nil)
      let .error err := frontMDOf o.src.view o.src.cfg o.src.e | return none
      let o ← withCurrHeartbeats <| RCBDriver.sourceOf e (fun v => codeView env (RCBDriver.natExternView v)) c.panicAsDefault
      let .ok s := Middle.NestFront.restrict o.src | return none
      let code := codeNames env s.view s.names
      return if code.isEmpty then none else some (o, s, err, code) : MetaM (Option (RCBDriver.Source × FrontSrc × EraseError × List Name))) | return none
  let ts := if code.isEmpty then nestedTypes s₀ else List.nil
  let why := if !code.isEmpty then s!"{showDefs code} {if code.length == 1 then "is an opaque constant" else "are opaque constants"} of Lean's logic \
      (`partial`, or `opaque` with `@[implemented_by]`), and the program runs the code, of which the logic says nothing"
    else if ts.isEmpty then err₀.describe else s!"the program has the nested inductive types {showDefs ts}"
  let s ← try
      match Middle.NestFront.restrict (← Middle.NestFront.saturate o) with
      | .ok s => pure s
      | .error _ => pure s₀
    catch _ => pure s₀
  let s := if ts.isEmpty then { s with names := Middle.NestFront.once (s.names ++ o.src.names) } else s
  -- a type that only Lean's kernel computes is written into the program
  let s ← match Middle.NestFront.boxN s with
    | .error (.failed _) => try Middle.NestFront.castSource s catch _ => pure s
    | _ => pure s
  -- the check of the compiled bodies reads Lean's equation theorems
  let now ← getEnv
  let s := if ts.isEmpty then s else Middle.NestFront.withLean now s
  let why := match err₀ with
    | .failed m => if ts.isEmpty && code.isEmpty then s!"the eraser does not compute a type of the program by itself ({m}), and it is written into the \
        program as Lean's kernel computes it" else why
    | _ => why
  match h : Middle.NestFront.boxN s with
  | .error err => return some (.error ⟨"front", if ts.isEmpty then err.describe else s!"{err.describe} ({why})"⟩)
  | .ok L => return some (.ok (Compiled.ofNested c h why code ((sourceTrace o).push s!"no_theorem_of_the_front={why}")))

/-- The front `.kernel`. -/
def compileKernel (c : Config) (e : Lean.Expr) (source? : Option RCBDriver.Source := none) : CoreM (Except Refusal (Compiled c)) := do
  let o ← match source? with
    | some o => pure o
    | none => (sourceOf c e).run'
  match frontMDOf o.src.view o.src.cfg o.src.e with
  | .error err =>
    if let some r ← (compileNested c e).run' then return r
    let env ← getEnv
    return .error (frontRefusal o.src err fun f => if env.contains (Middle.Inline.Hyd.Repl.implEqName f) then none else target? env f)
  | .ok L =>
    let ds := Thunk.mk fun _ => kernelPure c.route.box o.src
    return .ok { box := L, pure := ds, out := Thunk.mk fun _ => ds.get >>= emit c, source? := some o, words := o.words, trace := sourceTrace o
                 logical := logicalDefs (← getEnv) o.src L
                 linkedK := fun _ h => by cases h; rfl }

/-- The route of the theorem `Middle.Inline.Hyd.lcnfVeirHyd_related` for the constant `e`, if it gives a text. Otherwise the step
that fails. -/
def lcnfRoute (c : Config) (e : Lean.Expr) :
    CoreM (Except String ((P : Middle.Inline.Hyd.LcnfProgram) × {o : Output // emit c P.run.ds = .ok o})) := do
  let some n := e.constName? | return .error "the program is not a definition"
  let P ← try Middle.Inline.Hyd.lcnfProgram n (c.envFuel.getD 300) c.route.box
    catch ex => pure (.error s!"Lean's compiler: {← ex.toMessageData.toString}")
  match P with
  | .error w => return .error w
  | .ok P =>
    -- the source of the theorem, in which each function with a compiled body has all its arguments: without them it has no value
    let P ← P.expanded
    match h : emit c P.run.ds with
    | .ok o => return .ok ⟨P, o, h⟩
    | .error r => return .error s!"the text (`emit`): {r}"

/-- The definitions that the constant `e` reaches, not through the message of a panic, and that have an `@[implemented_by]` target without a
theorem (`@[hydropus_impl]`). Lean's compiler uses the target, so the front `.compiler` does too. -/
def unprovedTargets (env : Environment) (e : Lean.Expr) : List (Name × Name) :=
  let isExtern := (RCBDriver.natExternView (EnvView.ofEnvironment env)).isExtern
  let names := (Middle.Inline.Hyd.Repl.reach env isExtern (e.constName?.getD .anonymous)
    (clean := RCBDriver.panicToDefault env.find?)).toList
  names.filterMap fun f => if env.contains (Middle.Inline.Hyd.Repl.implEqName f) then none else (target? env f).map (f, ·)

/-- **The front `.compiler`.** The program is that of the theorem's route (`lcnfRoute`) wherever this route gives a text, so the text is
that of the theorem whether or not its hypotheses are computed (`compile_correct_compiler`, `Hydropus/Correct.lean`). Otherwise the
program is that of the eraser of the driver (`compilerBox`), and no theorem speaks about it. -/
def compileCompiler (c : Config) (e : Lean.Expr) : CoreM (Except Refusal (Compiled c)) := do
  let unproved := unprovedTargets (← getEnv) e
  match ← lcnfRoute c e with
  | .ok ⟨P, o, h⟩ =>
    return .ok { box := (P.run.lenv, P.run.main), pure := Thunk.pure (.ok P.run.ds), out := Thunk.pure (.ok o), lcnf := .ok P, unproved,
                 trace := #["lcnf_route=theorem"], linked := fun _ h' => by cases h'; exact h.symm }
  | .error w =>
    let env ← getEnv
    return (← compilerBox c e).map fun (L, tr) =>
      let ds := Thunk.mk fun _ => (lboxToPure c.route.box L).mapError (withExternReasons env L)
      { box := L, pure := ds, out := Thunk.mk fun _ => ds.get >>= emit c, lcnf := .error w, unproved, trace := tr.push s!"lcnf_route=eraser ({w})" }

/-- **The compiler**: a term over the environment, and a configuration. `source?` is the source for the kernel front, if it is known
(`sourceChecked`). -/
def compile (c : Config) (e : Lean.Expr) (source? : Option RCBDriver.Source := none) : CoreM (Except Refusal (Compiled c)) :=
  match c.front with
  | .kernel => compileKernel c e source?
  | .compiler => compileCompiler c e

/-- The module of an output, for the printer of LLVM IR. Without own number functions it is the part of the module if the text is that of the part. -/
def moduleOf (c : Config) (o : Output) : Option PureVeir.Compiler.MModule :=
  if o.whole then (c.route.emitBig o.pure).map (·.2.C.module) else
  if o.big then (c.route.emitBig o.pure).map fun p => (Middle.Inline.Big.partC p.2.C).module else
    (c.route.emit o.pure).map fun q => match Middle.Inline.Big.partOf q with
      | some q' => if q'.C.module.print == o.text then q'.C.module else q.C.module
      | none => q.C.module

/-! ## The checks of the theorem -/

/-- The computed premises of the theorem, as one Boolean value: the check of the user's program `u.user` and of the step to `u.src`
(`Middle.Inline.Hyd.sourceEnv`, which knows also the operations of `Nat` on bits and those on word arrays: `Middle.Word.machAny`), and the two checks
of `u.src`. `fuel` is the option `envFuel`. -/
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

/-- What the check of the typed environment gives. -/
abbrev TypedEnv (u : Middle.Inline.Hyd.Prep.UserSource) : Type _ := Except String (Middle.Inline.Hyd.Prep.Prepared u.user u.new u.main)

/-- The line for the result of the check of the typed environment, with the declaration at which it stops. -/
def envCheckOf (u : Middle.Inline.Hyd.Prep.UserSource) (r : TypedEnv u) : Check :=
  let name := if u.repl.isSome then "replCheckD" else "prepCheckD"
  match r with
  | .ok _ => ⟨name, true, ""⟩
  | .error m => ⟨name, false, s!"the typed environment: {m}"⟩

/-- The check of the typed environment. -/
def envCheck (fuel : Option Nat) (u : Middle.Inline.Hyd.Prep.UserSource) : Check := envCheckOf u (Middle.Inline.Hyd.sourceEnv fuel u)

/-- **The three computed premises** of the theorem for the kernel front, one by one, with the construct at which one fails.
`checks_eq` (`Hydropus/Correct.lean`): all hold if and only if `checksB` is true. -/
def checks (fuel : Option Nat) (u : Middle.Inline.Hyd.Prep.UserSource) : List Check := List.cons (envCheck fuel u) (frontChecks u.src)

/-! ## The checks of the theorem at a program with nested types -/

/-- **What the theorem for nested types compares the program with**: the translated program, without nested types, and the data of the two
comparisons. All of it comes from an untrusted generator; the checks judge it. -/
structure Translation where
  /-- The translated program. -/
  src : FrontSrc
  /-- The pairs of constants, for the comparison of the two Lean programs. -/
  corr : Middle.NestFront.CorrData
  /-- The pairs of constants and types, for the comparison of the two λ□ programs. -/
  box : Middle.NestErase.NData
  /-- For each recursive function of the program its number of arguments and the arguments that its recursion takes apart. -/
  trees : List (Name × Nat × Middle.NestFront.LTree)

/-- A source by itself, without a step after it, for the check of the typed environment. -/
def alone (s : FrontSrc) : Middle.Inline.Hyd.Prep.UserSource :=
  { user := s, new := fun _ => none, main := s.e, axioms := List.nil, changed := List.nil }

/-- The fuel of the two comparisons. -/
def corrFuel : Nat := 1000

/-- The fuel of the check of the recursive functions. -/
def recFuel : Nat := 100

/-- **The check of the recursive functions**: each function of the translated program and its compiled body have a common reduct after the case
distinctions of its tree. It is done in the typed environment that `sourceEnv` gives. -/
def recsCheckB (fuel : Option Nat) (s : FrontSrc) (t : Translation) : Bool := match Middle.Inline.Hyd.sourceEnv fuel (alone t.src) with
  | .ok r => Middle.NestFront.recsB false r.1.2.2.2.2.2.2.henv r.1.2.2.2.2.2.2.hwf EraseProof.MachineEnv.Lazy.driverFuels recFuel
      (t.corr.tab (Middle.NestFront.envOf s)) (Middle.NestFront.depsEnv t.src) (Middle.NestFront.treesFn t.trees)
  | .error _ => false

/-- The computed premises of `compile_correct_nested`, as one Boolean value. -/
def nestedChecksB (fuel : Option Nat) (s : FrontSrc) (t : Translation) : Bool :=
  viewNamesB s.view s.names && (Middle.Inline.Hyd.sourceEnvB fuel (alone t.src) && frontEndB t.src && frontChecksCB t.src) &&
    Middle.NestFront.corrDepsB t.corr corrFuel s t.src && Middle.NestFront.boxesB t.box corrFuel s t.src && recsCheckB fuel s t && Middle.NestFront.eqnsB s

/-- The trees of the recursive functions, and the functions without one. -/
def recTrees (fuel : Option Nat) (s s' : FrontSrc) (corr : Middle.NestFront.CorrData) :
    List (Name × Nat × Middle.NestFront.LTree) × List (Name × String) := match Middle.Inline.Hyd.sourceEnv fuel (alone s') with
  | .ok r => Middle.NestFront.treesOf false r.1.2.2.2.2.2.2.henv r.1.2.2.2.2.2.2.hwf EraseProof.MachineEnv.Lazy.driverFuels recFuel 4
      (corr.tab (Middle.NestFront.envOf s)) (Middle.NestFront.depsEnv s')
      (Middle.NestFront.tracedTrees s (Thunk.mk fun _ => Middle.NestFront.callsOf s Middle.NestFront.traceFuel))
  | .error _ => (List.nil, List.nil)

/-- The generator of the translation. Its declarations do not stay in the environment. -/
def translationOf (fuel : Option Nat) (s : FrontSrc) : MetaM (Except String Translation) := do
  let saved ← getEnv
  try
    let (s', g) ← Middle.NestFront.translate s.e RCBDriver.natExternView
    -- a theorem of the translated program enters by its statement if the typed environment refuses its proof
    let s' := (Middle.Inline.Hyd.Statement.sourceByStatement fuel s').source.user
    let env ← getEnv
    let corr := Middle.NestFront.dataOf false (Middle.NestFront.envOf s) (Middle.NestFront.depsEnv s') (g.pairs env s'.names)
    let box := match Middle.NestFront.boxN s, frontMDOf s'.view s'.cfg s'.e with
      | .ok q, .ok q' => g.data env q.1 q'.1
      | _, _ => { inds := List.nil, cons := List.nil, maps := List.nil }
    return .ok ⟨s', corr, box, (recTrees fuel s s' corr).1⟩
  catch ex => return .error (← ex.toMessageData.toString)
  finally setEnv saved

/-- The first pair of constants at which the comparison of the two Lean programs fails, with the terms. -/
def corrDetail (s : FrontSrc) (t : Translation) : String :=
  let σ := Middle.NestFront.envOf s
  let σ' := Middle.NestFront.depsEnv t.src
  let T := t.corr.tab σ
  let terms (a b : Lean.Expr) : String := match Middle.NestFront.corrWhy T a b with
    | some (x, _) => s!", at the term {((toString x).take 200).toString}"
    | none => ""
  if !Middle.NestFront.corrB T corrFuel s.e t.src.e then s!"the main term{terms s.e t.src.e}"
  else match t.corr.heads.find? fun h => !Middle.NestFront.headOkB false T σ σ' corrFuel h with
    | some h =>
      let why := match σ.unfold? h.c, σ'.unfold? h.c' with
        | some (_, v), some (_, v') => terms v v'
        | _, _ => ""
      let why := if why.isEmpty then match Middle.NestFront.recBody? σ h.c, Middle.NestFront.recBody? σ' h.c' with
        | some (_, v), some (_, v') => terms v v'
        | _, _ => "" else why
      s!"`{RCBDriver.showDef h.c}`{why}"
    | none => "the table of the constants"

/-- **The computed premises of `compile_correct_nested`**, one by one, with the construct at which one fails (`nestedChecks_eq`). -/
def nestedChecks (fuel : Option Nat) (s : FrontSrc) (t : Translation) : List Check :=
  let translated (k : Check) : Check := { k with name := s!"{k.name} (translated program)" }
  let first : Check := ⟨"viewNamesB", viewNamesB s.view s.names, "a declaration has another name"⟩
  let corr : Check := ⟨"corrDepsB", Middle.NestFront.corrDepsB t.corr corrFuel s t.src,
    s!"the program and the translated program differ in {corrDetail s t}"⟩
  let boxes : Check := ⟨"boxesB", Middle.NestFront.boxesB t.box corrFuel s t.src, "the λ□ programs of the program and of the translated program do not \
    correspond, or the λ□ program is not well formed"⟩
  let b := recsCheckB fuel s t
  let recs : Check := ⟨"recsCheckB", b, if b then "" else match (recTrees fuel s t.src t.corr).2 with
    | (f, w) :: _ => s!"the recursive function `{RCBDriver.showDef f}`: {w}"
    | _ => "the equation of a recursive function"⟩
  let eqns : Check := ⟨"eqnsB", Middle.NestFront.eqnsB s, Middle.NestFront.eqnsWhy s⟩
  List.cons first ((List.cons (envCheck fuel (alone t.src)) (frontChecks t.src)).map translated ++
    List.cons corr (List.cons boxes (List.cons recs (List.cons eqns List.nil))))

/-! ## The premise that the program has a value -/

/-- What the command knows about the premise of a theorem that the program has a value. -/
inductive ValueTest where
  /-- It fails, and the theorem says nothing: a test finds no value (`hasValue?`). -/
  | fails (why : String)
  /-- An evaluator with a soundness theorem gives this value (`preparedValue`, `termValue`, `runValue`, `unaryValue`). -/
  | proved (n : Nat)
  /-- The test comes to this number. No theorem is proved about the test. -/
  | found (n : Nat)
  /-- The test does not decide it. The lines say at which functions the program has no value, if its run comes to them. -/
  | unknown (notes : List String)

/-- A number for a message. -/
def showNumber (n : Nat) : String := if n < 2 ^ 512 then toString n else s!"a number of {Nat.log2 n + 1} bits"

/-- The lines of `validate`. `premise` is the name of the premise. -/
def ValueTest.lines (premise : String) : ValueTest → List String
  | .fails why => List.cons s!"FAILS  {premise}: {why}" List.nil
  | .proved n => List.cons s!"holds  {premise}: the program has the value {showNumber n}" List.nil
  | .found n => List.cons s!"tested, not proved  {premise}: the program has the value {showNumber n}" List.nil
  | .unknown notes => List.cons s!"not computed  {premise}: the program has a value, a number" notes

/-- The functions that the λ□ program of `s` calls. -/
def calledIn (s : FrontSrc) : Name → Bool :=
  match frontMDOf s.view s.cfg s.e with
  | .error _ => fun _ => false
  | .ok L =>
    let used : Std.HashSet Kername := .ofList ((RCBDriver.tidy L.1 L.2).map (·.1))
    fun f => used.contains (toKername f)

/-- **The test whether the program `s` has a value in the semantics of the theorem** (`Middle.Inline.Hyd.hasValue?`): one for all sources and both fronts. With a number comes the cost
of `HasValue.Answer.number`, if the evaluators with a soundness theorem have the rules of the run. `isNat` says that the main term is a number; else it is a function or a program with operations, and its body is not run. Where the test does not decide,
the premise fails if the program calls a function for which no call has a value. -/
def valueTest (s : FrontSrc) (unary : Bool) (calls : Middle.Inline.Hyd.HasValue.Calls) (isNat : Bool := true)
    (steps : Nat := Middle.Inline.Hyd.HasValue.maxSteps) : ValueTest × Option Nat :=
  let ofParts (parts : List Middle.Inline.Hyd.HasValue.Part) : ValueTest :=
    let show1 (p : Middle.Inline.Hyd.HasValue.Part) : String := s!"`{p.name}` ({p.why})"
    let never := parts.filter (·.never)
    let called := if never.isEmpty then List.nil else never.filter fun p => calledIn s p.name
    if !called.isEmpty then
      .fails s!"the program calls {", ".intercalate (called.map show1)}, and such a call has no value in the semantics of the theorem: Lean's kernel does not reduce it to the body of the \
        function"
    else match parts.filter (!·.never) with
      | List.nil => .unknown List.nil
      | ps => .unknown (List.cons s!"The theorem says nothing if the run comes to a part without a value in its semantics. Definitions with one: {", ".intercalate (ps.map show1)}." List.nil)
  match Middle.Inline.Hyd.hasValue? s unary calls steps with
  | .number n cost plain => (.found n, if plain then some cost else none)
  | .no why => (.fails s!"the program has no value in the semantics of the theorem: {why}", none)
  | .undecided why => (.unknown (List.cons s!"{why}." List.nil), none)
  | .other parts => (if isNat then .fails "the value of the program in the semantics of the theorem is no number" else ofParts parts, none)
  | .long parts => (ofParts parts, none)

/-- The depth of the evaluators in the typed environment, for the stack. -/
def valueDepth : Nat := 3000

/-- The steps of the test before an evaluator runs, where the test computed operations at once. -/
def exactSteps : Nat := 20000

/-- The steps of the test for a value (`valueTest`) where there is no typed environment: where the command only compiles or runs the program, or where the test runs again later. -/
def quickSteps : Nat := 20000

/-- The largest cost of such operations (`HasValue.Answer.number`) at which an evaluator can run. -/
def exactCost : Nat := 500

/-- **`valueTest` in the typed environment of the theorem.** `accepts` is the oracle for calls of recursive functions, and `run?` the evaluator with this oracle, which has a soundness
theorem (`preparedValue`, `termValue`). The evaluator has no bound on its work and takes exponential time where a step fails. So it runs only where the test finds a number by rules that
the evaluator has. If the test computed operations at once in unary arithmetic, it runs again without that first, for `exactSteps` steps.

First the test runs for `quickSteps` steps without the oracle, which can take a minute for one call: a run that comes to a term without a value does so whatever the oracle says, so this
answer does not depend on the time limit. -/
def typedValue (s : FrontSrc) (unary : Bool) (accepts : Name → List Level → List Lean.Expr → Bool) (run? : Nat → Option Nat) (isNat : Bool := true) : ValueTest :=
  if let (.fails why, _) := valueTest s unary .conv isNat quickSteps then .fails why else
  match valueTest s unary (.typed accepts) isNat with
  | (.found n, some cost) =>
    let same : Bool := cost == 0 || (cost ≤ exactCost && match Middle.Inline.Hyd.hasValue? s unary (.typed accepts) exactSteps (exact := true) with
      | .number _ _ plain => plain
      | _ => false)
    if same then ((run? valueDepth).map .proved).getD (.found n) else .found n
  | (t, _) => t

/-- `typedValue` for a source of the front `.compiler`, in the typed environment of its hypotheses. -/
def termTest {s : FrontSrc} (a : Middle.AllProg.AdeqOKB s) : ValueTest :=
  typedValue s true (Middle.Inline.Hyd.termOracle a) (Middle.Inline.Hyd.termValue a)

/-- The seconds for the value of a program, besides those of the option `timeLimit` for the other premises. -/
def valueSeconds (c : Config) : Nat := min 60 (c.timeLimit / 4)

/-- **The test `x` for a value, with a limit of its own** (`valueSeconds`). After it nothing is known about the value, and the theorem still applies: a slow test takes the theorem from no
program. -/
def valueWithin (c : Config) (x : Unit → ValueTest) : CoreM ValueTest := do
  return (← within (valueSeconds c) (IO.lazyPure x)).getD
    (.unknown (List.cons s!"The test for a value has not ended after {valueSeconds c} s (a quarter of the option `timeLimit`, and at most 60 s)." List.nil))

/-- `valueTest` for a program with nested types, with the condition `Takes` of the trees `ts`. `run?` is the evaluator with a soundness theorem, which gives the value for the theorems
`compile_correct_nested_run` and `compile_correct_compiler_nested_run`. It runs where the test finds a number and no operation in unary arithmetic is large, or if `always`.
A program whose trees come from its own run may have no value with them, so there a premise that nothing decides counts as one that fails. -/
def nestedValue (s : FrontSrc) (unary : Bool) (ts : List (Name × Nat × Middle.NestFront.LTree)) (run? : Unit → Option Nat) (always : Bool := false) : ValueTest :=
  let proved? (t : ValueTest) : ValueTest := match run? () with
    | some n => .proved n
    | none => t
  match valueTest s unary (.trees ts) with
  | (.found n, cost) => if always || cost.any (· ≤ 10000) then proved? (.found n) else .found n
  | (.unknown notes, _) =>
    if ts.any (·.2.2.partialB) then proved? (.fails "the evaluator gives no value for the program with these case distinctions")
    else if always then proved? (.unknown notes) else .unknown notes
  | (t, _) => t

/-- **Whether the theorem for nested types applies**: the lines of `validate`, or why there is no translated program, and what is known about the value (`nestedValue`). -/
def nestedReport (fuel : Option Nat) (s : FrontSrc) (always : Bool := false) : MetaM (Except String (List Check × ValueTest)) := do
  return (← withCurrHeartbeats <| translationOf fuel s).map fun t =>
    (nestedChecks fuel s t, nestedValue s false t.trees (fun _ => Middle.NestFront.runValue s t.trees Middle.NestFront.traceFuel) always)

/-- The text for a source; none if the compiler refuses it. -/
def textOf (c : Config) (s : FrontSrc) : Option String := ((kernelPure c.route.box s >>= emit c).toOption).map (·.text)

/-- The source `u` without the replacements of `o`, for the reason that the checks `cs` of `o` do not hold. -/
def withoutRepls (o u : RCBDriver.Source) (cs : List Check) : RCBDriver.Source :=
  let why := ((cs.find? (!·.holds)).map fun k => s!"{k.name}: {k.detail}").getD ""
  { u with unreplaced := true, refused := o.refused ++ o.replaced.map fun (f, g) => (f, g, s!"with it the correctness theorem does not apply, {why}") }

/-- The name of the premise that the program has a value, and its names in `valueCheck` where the test finds the value without a proof, and where nothing decides the premise. -/
def valueName : String := "LeanMN.Eval"
def valueTested : String := "LeanMN.Eval, tested"
def valueOpen : String := "LeanMN.Eval, not computed"

/-- The premise of the theorem that the program has a value. It holds here if the test does not say that it fails. Then the detail has the value, and the name says whether it is
proved; under the name `valueOpen` it has the notes. `validate` reads them, so the test does not run twice. -/
def valueCheck : ValueTest → Check
  | .fails why => ⟨valueName, false, why⟩
  | .proved n => ⟨valueName, true, s!"the program has the value {showNumber n}"⟩
  | .found n => ⟨valueTested, true, s!"the program has the value {showNumber n}"⟩
  | .unknown notes => ⟨valueOpen, true, "\n".intercalate notes⟩

/-- `valueCheck` for a source of the kernel front, without a typed environment. -/
def quickValue (c : Config) (o : RCBDriver.Source) : List Check := List.cons (valueCheck (valueTest o.src false .conv (c.io == .none) quickSteps).1) List.nil

/-- `valueCheck` for a source of the kernel front, in the typed environment `r` of its check. -/
def kernelValue (c : Config) (u : Middle.Inline.Hyd.Prep.UserSource) : TypedEnv u → CoreM (List Check)
  | .error _ => return List.nil
  | .ok r => return List.cons (valueCheck (← valueWithin c fun _ =>
      typedValue u.src false (Middle.Inline.Hyd.preparedOracle r) (Middle.Inline.Hyd.preparedValue r) (c.io == .none))) List.nil

/-- The computed premises for the typed environment `r` of the source `u` (`envChecks_eq`). -/
def envChecks (u : Middle.Inline.Hyd.Prep.UserSource) (r : TypedEnv u) : List Check := List.cons (envCheckOf u r) (frontChecks u.src)

/-- They are the premises of the theorem. -/
theorem envChecks_eq (fuel : Option Nat) (u : Middle.Inline.Hyd.Prep.UserSource) : envChecks u (Middle.Inline.Hyd.sourceEnv fuel u) = checks fuel u := rfl

/-- The computed premises for a source of the driver (`envChecks`), with the value. The typed environment is made once. -/
def checksOf (c : Config) (o : RCBDriver.Source) : CoreM (List Check) := do
  let r := Middle.Inline.Hyd.sourceEnv c.envFuel o.toUserSource
  return envChecks o.toUserSource r ++ (← kernelValue c o.toUserSource r)

/-- The source `o` by the rule that a theorem enters by its statement (`RCBDriver.Source.byStatement`), with its checks. The typed environment can take minutes, so it is not built if another check fails, for
no axiom changes that. The test for a value has few steps then and looks at calls by the reduction of Lean's kernel (`quickValue`). For the source with the axioms it has all its steps and
the typed environment (`kernelValue`). -/
def checkedSource (c : Config) (o : RCBDriver.Source) : CoreM (RCBDriver.Source × List Check) := do
  let front := frontChecks o.src ++ quickValue c o
  if !front.all (·.holds) then return (o, front)
  let fails (w : String) : RCBDriver.Source × List Check :=
    (o, List.cons ⟨if o.repl.isSome then "replCheckD" else "prepCheckD", false, w⟩ front)
  match o.byStatement c.envFuel with
  | .error (w, _) => return fails s!"the typed environment: {w}"
  | .ok o' => if o'.assumed.length == o.assumed.length || textOf c o.src == textOf c o'.src then return (o', ← checksOf c o') else
      return fails "the program with axioms in place of its refused proofs has another text"

/-- **The source for the theorem, with its checks**: `sourceOf c e` by the rule that a theorem enters by its statement (`checkedSource`). If the checks do not
hold and the program has replacements, it is the source without them, if the checks hold for that one (`Source.unreplaced`).

The text is that of `sourceOf c e`, unless the replacements are left out. An axiom of this kind is a declaration that Lean's kernel alone has checked, and
`Source.assumed` lists it. See `sourceChecked` for the option `unfold`. `o?` is `sourceOf c e`, if it is known. -/
def sourceTried (c : Config) (e : Lean.Expr) (o? : Option RCBDriver.Source := none) : MetaM (RCBDriver.Source × List Check) := do
  let o ← match o? with
    | some o => pure o
    | none => sourceOf c e
  let r ← checkedSource c o
  -- for a program that the front refuses there is another route (`compileNested`)
  if r.2.all (·.holds) || o.repl.isNone || refusedLoose o.src then return r
  -- the heartbeats that the checks used are not those of this source
  let (u, us) ← checkedSource c (← withCurrHeartbeats <| sourceOf { c with replace := false } e)
  return if us.all (·.holds) then (withoutRepls o u r.2, us) else r

/-- **The source for the theorem, with its checks** (`sourceTried`). If the checks do not hold for a source with functions that compute by unfolding
(`Source.unfolded`), the source without the unfoldings is tried too, so the option `unfold` takes the theorem from no program. `o?` is `sourceOf c e`, if it
is known. -/
def sourceChecked (c : Config) (e : Lean.Expr) (o? : Option RCBDriver.Source := none) : MetaM (RCBDriver.Source × List Check) := do
  let r ← sourceTried c e o?
  if r.2.all (·.holds) || r.1.unfolded.isEmpty then return r
  let r' ← withCurrHeartbeats <| sourceTried { c with unfold := 0 } e
  return if r'.2.all (·.holds) then r' else r

/-- `sourceChecked` with the limit of the option `timeLimit`. After it the source is `sourceOf c e`, and the check of the typed environment does not hold.
The test for a value has its own time besides (`valueWithin`). `o?` is as in `sourceChecked`. -/
def sourceWithin (c : Config) (e : Lean.Expr) (o? : Option RCBDriver.Source := none) : MetaM (RCBDriver.Source × List Check) := do
  match ← within (c.timeLimit + valueSeconds c) (sourceChecked c e o?).run' with
  | some r => return r
  | none =>
    let o ← withCurrHeartbeats <| sourceOf c e
    let late : Check := ⟨if o.repl.isSome then "replCheckD" else "prepCheckD", false, limitMessage c.timeLimit "the check of the typed environment"⟩
    return (o, List.cons late (frontChecks o.src ++ quickValue c o))

/-- **The source for a program that is compiled without the option `checked`.** It is `sourceOf c e`, but without the replacements if the two checks that
need no typed environment hold only then. If machine words come into the program by the replacements alone, all checks decide (`sourceWithin`): the typed
environment often refuses the definitions of these operations, and the cheap checks do not see it. If they have not ended after `timeLimit`, the replacements stay.
`o?` is `sourceOf c e`, if it is known, and `checked?` is the source of `sourceWithin c e`. -/
def sourceQuick (c : Config) (e : Lean.Expr) (o? checked? : Option RCBDriver.Source := none) : MetaM RCBDriver.Source := do
  let o ← match o? with
    | some o => pure o
    | none => sourceOf c e
  if o.unfolded.isEmpty && o.repl.isNone then return o
  let cs := frontChecks o.src
  -- the unfoldings are there for the theorem alone
  if !o.unfolded.isEmpty && !cs.all (·.holds) then
    let u ← withCurrHeartbeats <| sourceOf { c with unfold := 0 } e
    if (frontChecks u.src).all (·.holds) then return u
  if o.repl.isNone then return o
  if cs.all (·.holds) && o.words.isEmpty then return o
  let u ← withCurrHeartbeats <| sourceOf { c with replace := false } e
  if cs.all (·.holds) then
    if u.words.isEmpty then return ← match checked? with
      | some o => pure o
      | none => return (← withCurrHeartbeats <| sourceWithin c e).1
    return o
  return if (frontChecks u.src).all (·.holds) then withoutRepls o u cs else o

/-- What a step of `lcnfPure` or `LcnfPure.hyps` that fails means, for a message. `w` begins with the name of the step. -/
def lcnfWhy (w : String) : String :=
  let known : List (String × String) := [
    ("lcnfCheckT", "the theorem does not cover the code that Lean's compiler makes"),
    ("lcnfCompile", "the translation from LCNF to λ□ refuses the program"),
    ("bridgeChk", "a literal, or a name, that the numbers of the run-time system do not allow"),
    ("m4Prog", "the λ□ passes: the parameters of an inductive type cannot be removed"),
    ("frontCheckS", "the λ□ program is not closed, or declares `Bool` or `Decidable` in another way"),
    ("natChecks", "the λ□ program has an operation without code, or one that is not applied to all its arguments"),
    ("passBOut", "λ□ to λpure"),
    ("natDeclB", "the declaration of `Nat` in the source"),
    ("wcheck", "the λpure program calls an operation without code"),
    ("adeqGen", "the check of the types of the Lean definitions"),
    ("frontCompile", "erasure of the Lean definitions"),
    ("certB", "the comparison of the output of Lean's compiler with the Lean definitions")]
  match known.find? fun k => w.startsWith k.1 with
  | some (k, m) =>
    -- `Acc.rec` has no typed model
    let hint := if (w.splitOn "block Acc").length > 1 then " (well-founded recursion, in the program or in a proof, which the typed environment does \
      not have)" else ""
    s!"{k} ({m}){(w.drop k.length).toString}{hint}"
  | none => w

/-- **The premises of the theorem that a compiled program needs, computed**: nothing if they hold, or the first that fails. For a program with nested types
its translation is made here.
For the front `.compiler` these are the hypotheses of `Middle.Inline.Hyd.lcnfVeirHyd_related`. -/
def Compiled.premises {c : Config} (p : Compiled c) : CoreM (Except String Unit) := do
  match p.source?, p.nested? with
  | some o, _ => match (← checksOf c o).find? (!·.holds) with
    | some k => return .error s!"{k.name}: {k.detail}"
    | none => return .ok ()
  | none, some s =>
    if (p.nestedTypes s).isEmpty then return .error p.refusal
    match ← (nestedReport c.envFuel s).run' with
    | .error w => return .error s!"the translation to a program without nested types: {w}"
    | .ok (cs, v) => match cs.find? (!·.holds), v with
      | some k, _ => return .error s!"{k.name}: {k.detail}"
      | none, .fails why => return .error s!"SrcEvalMA: {why}"
      | none, _ => return .ok ()
  | none, none => match p.lcnf with
    | .error w => return .error (lcnfWhy w)
    | .ok P => match ← P.run.hyps with
      | .ok _ => return .ok ()
      | .error w => return .error (lcnfWhy w)

/-- The kernel term of `compile_correct_compiler_replaced`: the main term of `u.user` with the declarations of `u.user`, in unary arithmetic
without `@[extern]`, and with a definition for each large literal, as in `lcnfInput`. -/
def replacedSource (u : Middle.Inline.Hyd.Prep.UserSource) : Middle.FrontProg.Closed.FrontSrc :=
  LcnfGen.Lit.withLits { u.user with cfg := { nat := .peano, extern := .preferLogical } }

/-- `o` with the compiled forms of Lean's environment for the definitions below the builtins of the certificate (`Nat.mod`), in place of those that
`EqDef.lean` makes: the tables of the builtins are about these. Only the entries `f._unsafe_rec` of the view change, no declaration of the program. -/
def withBuiltinForms (env : Environment) (o : RCBDriver.Source) : RCBDriver.Source :=
  let bb := LcnfGen.CsimpGen.belowBuiltins env
  let view := o.user.view
  { o with user := { o.user with view := { view with find? := fun n => match Compiler.isUnsafeRecName? n with
    | some c => if bb.contains c then env.find? n else view.find? n
    | none => view.find? n } } }

/-- **The hypotheses of `compile_correct_compiler_replaced`, computed**, for a program of the front `.compiler` that the kernel term does not
match since Lean's compiler has replaced functions by others (`@[csimp]`, `@[implemented_by]`): the typed environment has the proof that the
kernel term with the replacements of `sourceOf` is equal to the user's, and the LCNF program matches this term with the declarations of the
same source (`replacedSource`). The result is the source with this proof, and the name of the comparison that accepted; the field `assumed` of the
source says which theorems are axioms there, as in `sourceChecked`. A source without a value is refused (`valueTest`), as in `Compiled.assumed`. -/
def Compiled.replaced {c : Config} (p : Compiled c) (e : Lean.Expr) : MetaM (Except String (RCBDriver.Source × String × ValueTest)) := do
  let .ok P := p.lcnf | return .error "no program of the theorem's route"
  -- not `sourceOf c`: the LCNF program has the operations on machine words under their own names
  let o := withBuiltinForms (← getEnv) (← withCurrHeartbeats <| RCBDriver.sourceOf e RCBDriver.natExternView c.panicAsDefault (repls := true)
    (stay := isPrimEq (← getEnv)))
  -- all arguments at each use of a recursive function, as in `lcnfRoute`, with the configuration of `replacedSource`
  let s ← Middle.Inline.Hyd.expandSource { o.user with cfg := { nat := .peano, extern := .preferLogical } }
  let o := { o with user := { o.user with view := s.view } }
  let (some _, some _, some _) := (o.repl, o.replEnv, o.user.e.constName?) | return .error "no function is replaced"
  match o.byStatement c.envFuel with
  | .error (w, _) => return .error s!"replCheckD: {w}"
  | .ok o => match Middle.Inline.Hyd.sourceEnv c.envFuel o.toUserSource with
    | .error w => return .error s!"replCheckD: {w}"
    | .ok _ => match (valueTest (replacedSource o.toUserSource) true .conv (steps := quickSteps)).1 with
      | .fails why => return .error s!"SrcEval: {why}"
      | _ => match ← (P.withSource (replacedSource o.toUserSource)).run.hyps with
        | .ok r => match ← valueWithin c fun _ => termTest r.1.a with
          | .fails why => return .error s!"SrcEval: {why}"
          | v => return .ok (o, r.1.cmp.name, v)
        | .error w => return .error (lcnfWhy w)

/-- The functions that Lean's compiler has put for others by a `@[csimp]` theorem and that the kernel term does not have. A call may be of an auxiliary
function (`List.mapTR.loop`) or of a specialisation. -/
def Compiled.foreign {c : Config} (p : Compiled c) (env : Environment) : List Name :=
  match p.lcnf with
  | .error _ => []
  | .ok P =>
    let targets : NameSet := (Lean.Compiler.CSimp.ext.getState env).map.fold (init := {}) fun s _ e => s.insert e.toDeclName
    let names : NameSet := P.x.s.names.foldl (·.insert ·) {}
    let called : NameSet := (P.x.p.comps.flatten.filterMap (·.2)).foldl (init := {}) fun s d => LcnfGen.CsimpGen.partOf d.name s
    called.toList.filter fun n => targets.contains n && !names.contains n

/-- **The source `s` with the theorems and inductive propositions `hidden` as axioms**, without the declarations that only their proofs use. Also axioms
are the scripts of default proofs (`Lean.Syntax`), the texts of messages, as in `Prep.userOf`, and
the definitions with `String` in their type, such as the panicking functions. The main term, the other definitions and the other types stay. A theorem of `hidden` whose statement is
no evident proposition stays a theorem, with an axiom of the same statement as its proof, unless it is in `plain` (`Prep.hideThm`). -/
def withoutProofs (s : FrontSrc) (hidden : List Name) (plain : List Name := List.nil) : FrontSrc :=
  let axs := Middle.Inline.Hyd.Prep.hideScripts (Middle.Inline.Hyd.Prep.hideDecls hidden s.view plain)
  let noText (e : Lean.Expr) : Lean.Expr := e.replace fun
    | .lit (.strVal t) => some (.const (Middle.Inline.Hyd.Prep.messageName t) List.nil)
    | _ => none
  let read (n : Name) : Option ConstantInfo :=
    if Middle.Inline.Hyd.Prep.isMessage n then
      some (.axiomInfo { name := n, levelParams := List.nil, type := .const ``String List.nil, isUnsafe := false })
    else (axs.find? n).map fun
      | .defnInfo d => if d.type.getUsedConstants.contains ``String then Middle.Inline.Hyd.Prep.forget (.defnInfo d) else
        .defnInfo { d with value := noText d.value }
      | ci => ci
  let view : EnvView := { axs with find? := read }
  let ((), (_, order)) := (s.e.getUsedConstants.toList.forM (Middle.FrontProg.Closed.Inst.visit view)).run ({}, #[])
  -- no term names the definitions of the large literals (`Lit.withLits`)
  { s with view, names := LcnfGen.Lit.afterNat order.toList.reverse (s.names.filter fun n => (`_hydropus_largeLit).isPrefixOf n) }

/-- The axioms of `withoutProofs s hidden plain` that are none in `s`. The axiom that is the proof of a theorem has a name that `s` does not have (`Prep.statedName?`), so none is
left out. -/
def newAxioms (s : FrontSrc) (hidden : List Name) (plain : List Name := List.nil) : List Name :=
  let s' := withoutProofs s hidden plain
  s'.names.filter fun n => (s'.view.find? n matches some (.axiomInfo _)) && !(s.view.find? n matches some (.axiomInfo _))

/-- What the commands say of the theorems that enter by their statement, on both fronts, before their list. It does not say that the typed environment refuses a proof: the rule does
not try each one. -/
def assumedText : String :=
  "assumed by their statement, since the typed environment has no proof of them (a proof that was not tried or not accepted, or an inductive type that was not accepted, then with \
    its constructors and its recursor); only Lean's kernel has checked them"

/-- **The hypotheses of `compile_correct_compiler_assumed`, computed**: those of `compile_correct_compiler` for the kernel term in which the theorems and
inductive propositions that the typed environment refuses, and the theorems whose proof is not tried, enter by their statement (`Middle/Inline/Hyd/Statement.lean`).
The result is the list of these axioms, which Lean's kernel alone has checked, and the name of the comparison that accepted. A program without a
value in the semantics of the theorem (`valueTest`, for the program with these axioms) is refused: the theorem would say nothing about it. The second list
has the axioms that stand in the λ□ program and are no proofs: a program that computes with one of them has no value either (`getElem!` is in the instance of `xs[i]?`, and is not
called). It is empty where the test comes to a number, for then the run does not meet them. -/
def Compiled.assumed (c : Config) (P : Middle.Inline.Hyd.LcnfProgram) : CoreM (Except String (List RCBDriver.Assumption × List Name × String × ValueTest)) := do
  let r := Middle.Inline.Hyd.Statement.sourceByStatement c.envFuel (withoutProofs P.x.s List.nil)
  if let some w := r.refused then return .error (lcnfWhy s!"adeqGen: {w}")
  let s := withoutProofs P.x.s r.axs r.plain
  let axioms := (newAxioms P.x.s r.axs r.plain).map (RCBDriver.assumptionOf s.view)
  match ← (P.withSource s).run.hyps (old := false) with
  | .error w => return .error (lcnfWhy w)
  | .ok r => match ← valueWithin c fun _ => termTest r.1.a with
    | .fails why => return .error s!"SrcEval: {why}"
    | .unknown notes =>
      let used : Std.HashSet Kername := .ofList ((RCBDriver.tidy r.1.run.lenvE r.1.run.tb).map (·.1))
      let data := s.names.filter fun n => used.contains (toKername n) && s.view.find? n matches some (.axiomInfo _)
      return .ok (axioms, data, r.1.cmp.name, .unknown notes)
    | v => return .ok (axioms, List.nil, r.1.cmp.name, v)

/-- **The source of a program in which it has a value, by the test**: `s`, or if the test finds no number for it the source in which proofs that have no value are theorems
(`proofsOutSource`), with the number of these theorems. The semantics evaluates a proof that a function gets, and a cast in it has no value. A source that has its value without the step stays,
so the step takes the theorem from no program. It is under the limit of the option `timeLimit`, as its caller is, and no command that only compiles runs it. -/
def withValue (s : FrontSrc) : MetaM (FrontSrc × Nat) := do
  let test (s : FrontSrc) : ValueTest := (valueTest s true .conv (steps := quickSteps)).1
  if test s matches .found _ then return (s, 0)
  let (s', moved) ← Middle.Inline.Hyd.proofsOutSource s
  if moved.isEmpty || test s' matches .fails _ then return (s, 0)
  return (s', moved.length)

/-- Which theorem covers a program of the front `.compiler`, and what is known about its premise that the program has a value: `value` is not `.fails`. `moved` is the number of the
theorems of `withValue`. -/
inductive Compiled.Covered where
  /-- `compile_correct_compiler` -/
  | direct (value : ValueTest) (moved : Nat)
  /-- `compile_correct_compiler_assumed`, with the axioms, those in the λ□ program, and the name of the comparison -/
  | assumed (axioms : List RCBDriver.Assumption) (data : List Name) (cmp : String) (value : ValueTest) (moved : Nat)
  /-- `compile_correct_compiler_replaced`, with its source and the name of the comparison -/
  | replaced (o : RCBDriver.Source) (cmp : String) (value : ValueTest)
  /-- `compile_correct_compiler_nested`, with the nested types and the recursive functions. If `value` is `.proved`, `compile_correct_compiler_nested_run` has no premise left
  open. -/
  | nested (types eqns : List Name) (value : ValueTest)

/-- The hypotheses of `compile_correct_compiler` for the kernel term, with what is known about its value, or the first that fails. -/
def Compiled.direct (c : Config) (P : Middle.Inline.Hyd.LcnfProgram) : CoreM (Except String ValueTest) := do
  match ← P.run.hyps with
  | .error w => return .error (lcnfWhy w)
  | .ok r => match ← valueWithin c fun _ => termTest r.1.a with
    | .fails why => return .error s!"SrcEval: {why}"
    | v => return .ok v

/-- **The computed hypotheses for a program of the front `.compiler`**: which theorem covers it, or the first hypothesis of `compile_correct_compiler`
that fails. Where the code has functions that the kernel term does not have (`foreign`), the comparison without the replacements would search in vain,
and the replaced form is tried first. Where the typed environment refuses the kernel term, its theorems become axioms (`assumed`). A program with nested
types is first compared with its translation, which has the proofs as Lean has them. For the other two forms the source is that of `withValue`. -/
def Compiled.hypotheses {c : Config} (p : Compiled c) (e : Lean.Expr) : MetaM (Except String Compiled.Covered) := do
  let .ok P := p.lcnf | return .error (match p.lcnf with
    | .error w => lcnfWhy w
    | .ok _ => "")
  let mut nestedWhy : Option String := none
  -- `Lean.Syntax` in the script of a default proof (`Std.Range`) is no nested type of the program
  let types := Middle.NestFront.nestedTypes (withoutProofs P.x.s List.nil)
  if !types.isEmpty then
    match ← P.run.nested c.envFuel with
    | .ok r =>
      match nestedValue P.x.s true r.trees fun _ => Middle.NestFront.unaryValue P.x.s r.trees Middle.NestFront.traceFuel with
      | .fails why => nestedWhy := some s!"SrcEval: {why}"
      | v => return .ok (.nested types (Middle.NestFront.eqnNames P.x.s) v)
    -- a nested proposition can be an axiom below
    | .error w => nestedWhy := some s!"nested inductive types: {lcnfWhy w}"
  let foreign := !(p.foreign (← getEnv)).isEmpty
  -- that the program has no value is a better reason than a comparison that fails
  let mut noValue : Option String := none
  if foreign then
    match ← p.replaced e with
    | .ok (o, m, v) => return .ok (.replaced o m v)
    | .error w => if w.startsWith "SrcEval" then noValue := some w
  let (s, moved) ← withValue P.x.s
  let P := P.withSource s
  match ← Compiled.direct c P with
  | .ok v => return .ok (.direct v moved)
  | .error w =>
    let mut w := w
    if w.startsWith "adeqGen" then
      match ← Compiled.assumed c P with
      | .ok (as, data, m, v) => return .ok (.assumed as data m v moved)
      | .error w' => if w' != w then w := s!"{w}. With the theorems as axioms: {w'}"
    if !foreign then
      if let .ok (o, m, v) ← p.replaced e then return .ok (.replaced o m v)
    return .error ((nestedWhy <|> noValue).getD w)

/-! ## Programs in λ□ -/

/-- The conjunct of `natChecks` that is false, after the λ□ passes. -/
def natChecksRefusal (p : GlobalDeclarations × LBTerm) : Option String := do
  let (g, t) ← Middle.LBoxNat.m4ProgK LBoxEntry.keepAll rounds (Middle.Unrec.unrecProg rounds p)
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

/-- The refusal of the verified reader at the message `m`. -/
def readerRefusal (text m : String) : Refusal :=
  let known := ["tVar", "tEvar", "tCoFix", "tLazy", "tForce", "primFloat", "primString", "primArray"]
  let bad := known.filter fun w => (text.splitOn ("(" ++ w)).length > 1
  ⟨"reader of λ□", if bad.isEmpty then (m.take 300).toString else s!"not supported: {", ".intercalate bad}"⟩

/-- The refusal of a route from the λ□ program `p` at the message `m`. -/
def lboxRefusal (p : GlobalDeclarations × LBTerm) (m : String) : Refusal :=
  let axioms := p.1.filterMap fun (n, d) => match d with
    | .constantDecl ⟨none⟩ => some s!"`{n.2}`"
    | _ => none
  ⟨"λ□ route", if axioms.isEmpty then (natChecksRefusal p).getD m
    else s!"the program has axioms: {", ".intercalate axioms}"⟩

/-- The result of a λ□ file, for `LBoxEntry.LBComputes`. -/
def PureResult.lres : PureResult → LBoxEntry.LRes
  | .value => .value
  | .unary => .unary
  | .bool => .bool
  | .apply n => .apply n

/-- A λ□ program from a file: the verified reader, the way to a λpure program that returns a number (`LBoxEntry.numLB`) with the optional λ□
passes `box`, and the check `wcheck` of the builtins. `Hydropus.lbox_file_correct` is the theorem. -/
def lboxFile (r : PureResult) (text : String) (box : Middle.Red.BoxOpts := {}) :
    Except Refusal ((GlobalDeclarations × LBTerm) × Array (Decl .impure)) :=
  match LBoxEntry.readLB text with
  | .error m => .error (readerRefusal text m)
  | .ok p => match LBoxEntry.numLB rounds r.lres p box with
    | .error m => .error (lboxRefusal p m)
    | .ok ds =>
      if E2E.NatW.wcheck ds then .ok (p, ds) else .error ⟨"λ□ route", "a declaration has a reserved name (`wcheck`)"⟩

/-- The λpure program for the route without reference counts, with the checks of `LBoxEntry.lbox_veir_correct`: for a program that the route
with counts refuses. For a Boolean or a function it starts from the program of `LBoxEntry.inputLB`. -/
def lboxOld (r : PureResult) (p : GlobalDeclarations × LBTerm) : Except Refusal (Array (Decl .impure)) :=
  match LBoxEntry.inputLB p r.lres with
  | .error m => .error ⟨"λ□ route", m⟩
  | .ok (p', _) => match LBoxEntry.routeLB (2 ^ 40) rounds p' with
    | .ok (ds, _) => .ok ds
    | .error err => .error (lboxRefusal p' (toString err))

/-! ## Programs in λpure -/

/-- The result of a λpure file, for `Middle.LPure.Link.toHyd`. A λpure file has no Boolean result: `pureFile` refuses `.bool`. -/
def PureResult.res : PureResult → Middle.LPure.Link.Res
  | .value => .value
  | .unary => .unary
  | .bool => .value
  | .apply n => .apply n

/-- The text is a λpure program of Peregrine (`peregrine lean-ir`), and not a λ□ program: the word after the first parenthesis. -/
def isPureText (text : String) : Bool := (((text.splitOn "(").drop 1).headD "").startsWith "impure_program"

/-- The builtins that the declarations call and for which the compiler has no code. -/
def badCalls (ds : Array (Decl .impure)) : List String :=
  ((ds.toList.flatMap Middle.LPure.Link.refsD).eraseDups.filter E2E.NatW.bad).map fun f => s!"`{f}`"

/-- A λpure program from a file: the reader, the translation `toHyd`, and the check `wcheck` of the builtins.
`Hydropus.pure_file_correct` is the theorem. -/
def pureFile (r : PureResult) (text : String) : Except Refusal (Array (Decl .impure)) :=
  if r = .bool then .error ⟨"λpure program", "the result `bool` is for λ□ files"⟩ else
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
