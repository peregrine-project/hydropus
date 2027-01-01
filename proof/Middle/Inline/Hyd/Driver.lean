import Middle.Inline.Hyd.DriverFront
import Middle.M4.DecFields
import Middle.Peregrine.Params
import Middle.Peregrine.Recursor
import Middle.RouteRR.RcB.Emit
import Middle.Inline.Hyd.LcnfMode
import Middle.Inline.Hyd.Route
import Middle.Inline.Hyd.Text
import PureVeir.Compiler.EmitRCN
import PureVeir.Compiler.EmitRCNum
import PureVeir.Compiler.RCBorrowEmit
import PureVeirTest.VeirHarness

/-!
# The route with the variants of the reference counting

The driver: the fronts, the
λ□ passes of mode `m4`, pass B with `Nat` builtins, the λpure passes `m4Ds`, the wrapper
translation, with one run of the front and the passes and several back ends:

`#rcb_emit [lcnf] [natext] [pow] [noenv] [force] [keeppanics] [fuel N] t [mode "m"] [rc "k1,k2,…"] [nocheck "k,…"] to "f"` writes
`f.<k>.pv.mlir`, `f.<k>.mlir` and `f.<k>.stats` for each kind `k`. **Without `mode` it is `m4`, and without `rc` the kind is
`hyd`.**

**The program and the premises of the theorem.** The λpure program is that of the compiler of the theorem,
`compileK4E 3` (`RCBDriver.prog`: the front `frontMDOf`, `etaOps`, `tailK4 3` with its guards). For the kernel front the driver
computes the premises of `Middle.Inline.Hyd.Prep.prep_value`: `frontEndB` and `frontChecksCB` on the prepared source, and
`prepCheckD` on the user's program and the step (one run of `frontGenC` and the two checks of its result, at the fuels `driverFuels` in turn; the
theorem holds for every list of fuels, and `fuel N` tries `N` after them; half a second at 75 declarations, 4 to 16 s at 180 to 330; `noenv` leaves it out, and
the line `hyp.env.why` says what is rejected when it is false). **No text is
written** if a computed premise is false, if the term is outside the fragment of the
kernel front, or if the compiler of the theorem gives no program; `.stats` then has the line `error=refused: …`. The lines
`hyp.…` give the computed premises, `hyps_not_computed` names the other one (always: the value
of the source `LeanMN.Eval`), `theorem` names the theorem that speaks about the text, or `none` with the reason. **`force`
writes the text anyway**: with false premises, with the front of `Meta` outside the fragment, and, if the compiler of the
theorem gives no program or the mode is not `m4`, with the copy of the route below (`etaOps`, `lamBox`, `passBOut`, `lamPure`,
no guard). For the LCNF front (`lcnf`) the program is that of the checked route
(`lcnfChecked`), if the hypotheses of `lcnfVeirHyd_mode` hold; else the same compiler runs after the eraser of that front, without a theorem.

**The source of the theorem** is made by `sourceOf` (`DriverFront.lean`), which the command `hydropus` calls too. A
panic is `default` there; `panics_as_default` names the functions, `panics_kept` those whose new value the kernel does not accept. With
`keeppanics` the panics stay, and a program that mentions one is refused. The `@[macro_inline]` functions (`||`, `&&`, `if`, …) are unfolded
there, so that an argument that Lean does not evaluate is not evaluated; `macros_kept` names the functions in which the kernel
does not accept the unfolding. For `lcnf`, `from_kernel_terms` names the functions that come from
their kernel terms because Lean compiles them to a function that the run-time system does not have.

The kinds:

* `hyd`: the default options of `Middle.Inline.Hyd.Route`: the checked inliner on λpure, `emitR`
  with masked resets, jumps for self tail calls, and the `Nat` functions on tagged words (`natTag`). The text is
  `Route.frontText {}` where the theorem applies, else `Route.text {}`, both after the gate (`RCBDriver.textOf`). `hyd-brn`,
  `hyd-brd`: plain resets, no reset; `hyd-nojp`: no reuse of memory in the bodies of join points; `hyd-noinl`: without the inliner; `hyd-nospec`: without the copies
  for function arguments, without the two moves and without `sink`; `hyd-nopush`: applications of join point parameters stay in the join
  point; `hyd-noknown`: a constructor of all fields of a known object builds a new one; `hyd-nomoves`: both;
  `hyd-nosink`: a value is computed where it is bound, also if only some paths use it;
  `hyd-nojoincall`: a recursive call that comes back can get copies, one for each branch that ends with the same code;
  `hyd-nocut`: every call in tail position stays a tail call for the borrow inference;
  `hyd-noloop`: without the jumps; `hyd-notag`: without `natTag`. `nocheck` does not change this;
* `hyd-direct`: `hyd` with the arguments of closure calls of arity 1 to 8 in registers; `hyd-nodirect`:
  without. The theorem for its text is `Route.text_correct` (`leanVeirHyd_of_front` from the kernel front). If the pass cannot
  read a companion, or a function other than `pg_apply_1` calls through a pointer, the module is the one without the option;
  then `.stats` has the line `direct=NOT applied` with the reason, and the command gives a warning. `direct=applied` in a module
  without closures means only that nothing prevented the pass;
* `rc0`, `rcb0`: the emitters of the theorems of `Middle.RouteRR.RcM.Front`, `emitRC0` (owned parameters) and
  `emitRCB0` (borrowed) on `srcDs ds`; `.stats` records whether the check `rcCheck0`, `rcCheckB0` holds;
* `br0`, `brn0`, `brd0`: the emitter of `Middle.RouteRR.RcR.leanVeirMR_of_front`, `emitR` (borrowed parameters, reset and
  reuse; masked resets, plain resets, no reset) on `srcDs ds`. **They require the check `rcCheckR0`**: the text is
  `reuseText` (`Middle/RouteRR/RcR/Driver.lean`), and a program that the check rejects gives an `error` line and no text.
  `nocheck` does not change this;
* `none`: `compileProg` (bump heap and collector, the emitter of the theorems);
* `n`: `compileProgRCN` (the owned-only pass, numbers freed);
* `ni`: `n` with the inline fast path of `pg_dec` (`inlineDec`), to separate its effect from
  borrowing;
* `b`: `compileProgRCB`: borrowed parameters (`inferBorrow`, `rcProgB`), the inline fast path of
  `pg_dec`;
* `bp`: as `b` with `projB := false` (a projection of a borrowed variable is incremented, as in
  the pass; the configuration of the proof);
* `nc`, `bc`, `bpc`: the counting builds of `n`, `b`, `bp` (`compileProgRCNCount`,
  `compileProgRCBCount`: calls of `pg_inc`/`pg_dec` renamed to the runtime's counting
  `pg_inc_c`/`pg_dec_c`; not timed).

**The text for LLVM** is `checkedText C` (`Middle/RouteRR/RcM/Check.lean`): it is written only if VeIR reads the module
`buildModule C.module` from it, the module that the theorems speak about. If it does not, `.stats` has an `error` line
and no text is written. `nocheck "k,…"` switches this off for the named kinds, for an emitter that `buildModule` does
not cover; the text is then `C.module.print`. Only the `hyd` kinds, `rc0`, `rcb0`, `br0`, `brn0` and `brd0` are the emitters of
the theorems.

This is the driver as a module of the library.

Nothing here is a theorem.
-/

open Lean Lean.Compiler.LCNF Erasure PureVeir.Compiler

namespace RCBDriver

instance : ToString LcnfProof.PassB.PassBError where
  toString
    | .unsupported w => s!"unsupported: {w}"
    | .malformed w => s!"malformed: {w}"

def ms (t0 : Nat) : IO Nat := do return (← IO.monoMsNow) - t0

/-- The ported λ□ passes's λ□ ports (`Middle.PG.pgProg`, `Middle/Peregrine/Mid.lean`; that module imports
E2E, so the definition is repeated here). -/
def pgProg (n : Nat) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  Middle.PG.liftProg (Middle.PG.cidProg (Middle.PG.deargProg (Middle.PG.cseProg
    (Middle.shrIter {} n (Middle.PG.cfProg (Middle.PG.alProg (Middle.shrIter {} n
      (Middle.PG.recProg p))))))))

/-- The builtins of pass B with `Nat`. -/
abbrev PB : Middle.M4.Prims := LcnfProof.PassB.N.natPrimsB

/-- The λpure passes of `Middle.M4.m4Ds`. -/
def m4Ds (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  Middle.M4.Glob.globDsP PB (Middle.Dead.deadDs (Middle.M4.Uncurry.uncurryDsP PB true
    (Middle.M4.Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))))

def lamBox (mode : String) (p : GlobalDeclarations × LBTerm) : Except String (GlobalDeclarations × LBTerm) :=
  match mode with
  | "m4" => match Middle.PG.dpProg (Middle.M4.decFields (pgProg 3 p)) with
    | some q => .ok (Middle.shrIter {} 3 q)
    | none => .error "dpProg failed"
  | _ => .ok p

/-- **The λpure program of the LCNF route for the declaration `n`**, if the computed hypotheses of
`Middle.Inline.Hyd.lcnfVeirHyd_mode` hold, or the first that fails. The premise that is left is the
evaluation of the source. -/
def lcnfChecked (n : Name) (box : Middle.Red.BoxOpts := {}) :
    CoreM (Except String (Array (Decl .impure) × List (Name × LcnfProof.PassB.Origin))) := do
  match ← Middle.Inline.Hyd.lcnfProgram n (box := box) with
  | .error e => return .error e
  | .ok P => return (← P.run.hyps).map fun _ => (P.run.ds, P.run.out.origins)

def lamPure (mode : String) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  match mode with
  | "nd" => ds
  | _ => m4Ds ds

/-- A lifted global's source, abbreviated. -/
def originStr : LcnfProof.PassB.Origin → String
  | .lam n b => s!"lam/{n} {((Serialize.to_sexpr b).toString).take 400}"
  | .fix n mfix i => s!"fix/{n} #{i} of {mfix.map fun d => (Serialize.to_sexpr d.name).toString}"

/-! ## Measurement-route extensions (not covered by a theorem) -/

def px (s : String) : FVarId := ⟨.str `m4pow s⟩
def letT (x : FVarId) (ty : Lean.Expr) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := x, binderName := `x, type := ty, value := v } k

/-- `Nat.pow` as a λpure declaration (the emitter has no builtin `Nat.pow`): `pow m n = if
n == 0 then 1 else pow m (n - 1) * m`, with the builtins `Nat.beq`, `Nat.sub`, `Nat.mul`. -/
def powDecl : Decl .impure :=
  let x0 := px "x0"; let x1 := px "x1"
  let tobj := LcnfProof.PassB.tobjTy
  let falseBr := letT (px "o") tobj (.lit (.nat 1)) <| letT (px "n1") tobj (.fap ``Nat.sub #[.fvar x1, .fvar (px "o")])
    <| letT (px "r") tobj (.fap ``Nat.pow #[.fvar x0, .fvar (px "n1")])
    <| letT (px "r2") tobj (.fap ``Nat.mul #[.fvar (px "r"), .fvar x0]) (.return (px "r2"))
  let trueBr := letT (px "o1") tobj (.lit (.nat 1)) (.return (px "o1"))
  LcnfProof.PassB.mkDecl (``Nat.pow) (List.cons x0 (List.cons x1 List.nil)) <|
    letT (px "z") tobj (.lit (.nat 0)) <|
    letT (px "c") (.const (`UInt8) List.nil) (.fap ``Nat.beq #[.fvar x1, .fvar (px "z")]) <|
    .cases ⟨`UInt8, tobj, px "c", #[.ctorAlt (E2E.NatW.boolAltInfo false) falseBr,
      .ctorAlt (E2E.NatW.boolAltInfo true) trueBr]⟩

/-- `Decidable.intro` with its parameter field (`ctorInfo decInd 0 3`), as pass B's `natCall` builds
the result of a `Decidable` builtin (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`: `Decidable.intro □ b □`). -/
def decCI3 : CtorInfo := LcnfProof.PassB.ctorInfo AsmNat.decInd 0 3

/-- After `dpProg` the program's `Decidable.intro` has no parameter field (two fields), while the
builtins' results keep it: the λpure objects disagree on the position of `decide` (λ□'s realizer
`RNatS` likewise builds `decT b` with the parameter). `fixDecC` drops the parameter field of the
builtins' `Decidable.intro` objects, so that the layouts agree (measurement route `dpdec`, not
covered by a theorem). -/
partial def fixDecC : Code .impure → Code .impure
  | .let d k =>
    let v := match d.value with
      | .ctor ci args h =>
        if ci.name == decCI3.name && ci.cidx == 0 && ci.size == 3 && args.size == 3 then
          LetValue.ctor { ci with size := 2 } (args.extract 1 3) h
        else d.value
      | v => v
    .let { d with value := v } (fixDecC k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (fixDecC v)) (fixDecC k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (alts.map fun
      | .alt n ps c h => .alt n ps (fixDecC c) h
      | .ctorAlt i c h => .ctorAlt i (fixDecC c) h
      | .default c => .default (fixDecC c)))
  | .uset x i y k h => .uset x i y (fixDecC k) h
  | .sset x i off y ty k h => .sset x i off y ty (fixDecC k) h
  | c => c

def fixDecDs (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  ds.map fun d => { d with value := match d.value with
    | .code b => .code (fixDecC b)
    | e => e }

/-- `powDecl` added when no declaration has the name `Nat.pow`. -/
def addPow (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if ds.any (·.name == ``Nat.pow) then ds else ds.push powDecl

/-- The text for LLVM: `checkedText`, or the plain print where the check is switched off. -/
def textFor (check : Bool) (C : Compiled) : Except String String :=
  if check then Middle.RouteRR.RcM.checkedText C else .ok C.module.print

/-! ## The compiler of the theorem, and the premises of the theorem

The program is not that of the copy of the route above (`lamBox`, `passBOut`, `lamPure`).
The copy has no `etaOps` and no guard, so a realised operation with too few arguments (`Nat.decEq` as the argument of
`instBEqOfDecidableEq`, for `==` on `Nat`) reaches pass B, whose output is then stuck, and the text is wrong. The
program is that of `compileK4E 3` (`Middle.ComposeK.Iface15.runKE 3`), and the copy is used only with `force`. -/

/-- The stage of `tailK4 3` (`tailChecked`) that refuses the program. -/
def whyTail (L : Pipeline.Spec.LProg) (box : Middle.Red.BoxOpts := .off) : String :=
  match Middle.Red.boxRun box 3 (Middle.Unrec.unrecProg 3 (Middle.EtaOps.etaOps L)) with
  | none => "the λ□ passes (m4Prog 3: the removal of constructor parameters fails)"
  | some L1 =>
    if !LcnfProof.PassB.N.WfB.wfE3B L1 then
      s!"the guard before pass B (wfE3B: opsB {LcnfProof.PassB.N.WfB.opsB L1.1 L1.2}, sizeEB \
        {LcnfProof.PassB.N.WfB.sizeEB L1.1 L1.2}, fmtB {LcnfProof.PassB.N.WfB.fmtB L1.1 L1.2}, selfB \
        {LcnfProof.PassB.N.WfB.selfB L1.1 L1.2})"
    else match LcnfProof.PassB.N.passBOut L1.1 L1.2 with
      | .error err => s!"pass B: {err}"
      | .ok o =>
        if !Middle.ComposeK.chainChecksB o.decls then "the guard before the λpure passes (chainChecksB)"
        else "pass B (its checked form refuses the program)"

/-- The premise of `Route.frontText_correct` that no option of the driver computes. -/
def neverComputed : List String :=
  ["LeanMN.Eval (the source term has a value, a number)"]

/-- The λpure program of the driver, with the lines for `.stats`. -/
structure ProgOut where
  st : List String
  /-- The program of `compileK4E 3`, or with `force` that of the old copy of the route; with `pow`, and `Nat.pow`. -/
  ds : Array (Decl .impure)
  origins : List (Name × LcnfProof.PassB.Origin)
  /-- The source of the theorem. -/
  src : Middle.FrontProg.Closed.FrontSrc
  /-- `Prep.prep_value` speaks about `src` and `ds`: the kernel front, no computed premise false, the program of
  `compileK4E 3`. -/
  ofTheorem : Bool

/-- **From the Lean term to the λpure program, with the premises of the theorem.** An error is a refusal, with the lines
computed so far: the term is outside the kernel front's fragment, a computed premise of the theorem is false, or the compiler
of the theorem gives no program. With `force` nothing is refused, and the lines say which theorem, if any, holds. `box` selects the
optional λ□ passes; the text of the theorem has those of the route (`Route.box`). -/
def prog (e : Lean.Expr) (mode : String) (lcnf : Option Name) (natext pow noenv force : Bool := false)
    (log : String → IO Unit := fun _ => pure ()) (panics : Bool := true)
    (fuel : Option Nat := none) (macros : Bool := true) (box : Middle.Red.BoxOpts := {}) :
    CoreM (Except (List String × String) ProgOut) := do
  let viewOf : EnvView → EnvView := if natext then natExternView else id
  let mut st : List String := [s!"nat=machine", s!"mode={mode}", "extern=preferAxiom",
    s!"natext={natext} (kernel front: only the Nat operations are extern)", s!"pow={pow} (λpure Nat.pow)",
    s!"force={force}", s!"noenv={noenv}", s!"box=inst {box.inst}, oneField {box.oneField}, fixConst {box.fixConst} (the optional λ□ passes)"]
  let t0 ← IO.monoMsNow
  -- the front; `src` is the source of the theorem, where the theorem's front made the program
  let s ← (sourceOf e viewOf panics macros).run'
  let src := s.src
  let names (l : List Name) : String := ", ".intercalate (l.map showDef)
  let mut front : Option (GlobalDeclarations × LBTerm × String × Bool) := none
  if let some n := lcnf then
    let (lenv, tb, done, dropped) ← (lcnfFront n viewOf panics).run'
    st := st ++ [s!"from_kernel_terms={names done}", s!"panics_as_default={names dropped}"]
    front := some (lenv, tb, "LCNF (#erase_lcnf, base phase)", false)
  else
    st := st ++ [s!"panics_as_default={names s.panics}", s!"panics_kept={names s.kept}",
      s!"macros_kept={names s.eager}",
      s!"through_kernel_value={names (s.under ++ s.noEq.map (·.1))}"]
    match EraseProof.Machine.NV.frontMDOf src.view src.cfg src.e with
    | .ok (lenv, tb) => front := some (lenv, tb, "pure (collectDepsMachine, erasePureD)", true)
    | .error (.outOfFragment why) =>
      if force then
        let (p, _) ← withoutArrayRepls (erase e src.cfg)
        match p with
        | .untyped lenv (some tb) => front := some (lenv, tb, s!"META (outside the fragment: {why})", false)
        | _ => throwError "front (Meta): no main term"
      else return .error (st, s!"the kernel front: outside the fragment ({why})")
    | .error err => throwError "front (frontMDOf): {err.describe}"
  let some (lenv, tb, path, kernel) := front | throwError "front: no program"
  st := st ++ [s!"front_path={path}", s!"front_ms={← ms t0}", s!"lbox_decls={lenv.length}"]
  -- the premises of the theorem on the source
  let mut theoremOf : String := if lcnf.isSome then "none (the hypotheses of the theorem of the LCNF front were not computed)"
    else if kernel then "Middle.Inline.Hyd.Prep.prep_value" else "none (front of `Meta`)"
  let mut notComputed : List String := neverComputed
  let mut bad : List String := []
  if kernel then
    let th ← IO.monoMsNow
    log s!"front {← ms t0} ms; source of {src.P.length} declarations; frontEndB ..."
    let hf := Middle.ComposeK.Iface9.frontEndB src
    log s!"frontEndB {hf} at {← ms th} ms; frontChecksCB ..."
    let hc := Middle.ComposeK.Iface15.frontChecksCB src
    log s!"frontChecksCB {hc} at {← ms th} ms"
    st := st ++ [s!"src_decls={src.P.length}", s!"hyp.frontEndB={hf}", s!"hyp.frontChecksCB={hc}"]
    if !hf then
      st := st ++ [s!"hyp.frontEndB.parts=collectMHypB {EraseProof.MachineEnv.collectMHypB src.P src.view src.cfg}, \
        casesShapeB {Pipeline.Spec.casesShapeB src.P}, \
        satSideFRB {Middle.ComposeK.Iface5.satSideFRB src.view src.cfg src.e}"]
    bad := (if hf then [] else ["frontEndB"]) ++ (if hc then [] else ["frontChecksCB"])
    if !noenv then
      log "prepCheckD ..."
      let te ← IO.monoMsNow
      st := st ++ [s!"env_fuels={Middle.Inline.Hyd.envFuels fuel}"]
      match Middle.Inline.Hyd.sourceEnv fuel s.toUserSource with
      | .ok _ => st := st ++ ["hyp.prepCheckD=true"]
      | .error why =>
        st := st ++ ["hyp.prepCheckD=false", s!"hyp.env.why={(why.take 400).toString}"]
        bad := bad ++ [s!"prepCheckD ({(why.take 160).toString})"]
      st := st ++ [s!"hyp.env_ms={← ms te}"]
      log s!"prepCheckD at {← ms th} ms"
    else
      notComputed := ["prepCheckD"] ++ notComputed
    st := st ++ [s!"hyps_ms={← ms th}"]
    unless bad.isEmpty do
      theoremOf := s!"none (false premises: {", ".intercalate bad})"
      unless force do
        return .error (st, s!"premises of the theorem are false on this source: {", ".intercalate bad}")
  let t1 ← IO.monoMsNow
  -- the λpure program: that of `compileK4E 3`; the old copy of the route only with `force`
  let mut out : Option (Array (Decl .impure) × List (Name × LcnfProof.PassB.Origin) × Bool) := none
  -- the LCNF front: the program of the checked route, if the hypotheses of its theorem hold
  if let some n := lcnf then
    if mode == "m4" && !noenv then
      let tl ← IO.monoMsNow
      match ← lcnfChecked n box with
      | .ok (ds, origins) =>
        out := some (ds, origins, false)
        theoremOf := "Middle.Inline.Hyd.lcnfVeirHyd_mode (lcnfVeirHyd_text)"
      | .error why => theoremOf := s!"none for this program ({why})"
      st := st ++ [s!"hyp.lcnfRun={out.isSome}", s!"hyps_ms={← ms tl}"]
  log "the compiler of the theorem after the front (etaOps, tailK4 3) ..."
  if out.isNone then match (if mode == "m4" then tailChecked (lenv, tb) box else none) with
  | some ds =>
    let origins := match Middle.Red.boxRun box 3 (Middle.Unrec.unrecProg 3 (Middle.EtaOps.etaOps (lenv, tb))) with
      | some L1 => match LcnfProof.PassB.N.passBOut L1.1 L1.2 with
        | .ok o => o.origins
        | .error _ => []
      | none => []
    st := st ++ ["route=checked (compileK4E 3: etaOps, unrecProg 3, m4Prog 3 and the optional λ□ passes, the guards, pass B, m4Ds)"]
    out := some (ds, origins, true)
  | none =>
    let why := if mode == "m4" then whyTail (lenv, tb) box else s!"mode {mode} is not the route of the theorem"
    unless force do
      return .error (st, s!"the compiler of the theorem gives no program: {why}")
    theoremOf := s!"none ({why})"
    -- `etaOps` also here: without it a realised operation with too few arguments makes pass B's output stuck
    let (lenv', tb') ← match lamBox mode (Middle.EtaOps.etaOps (lenv, tb)) with
      | .ok p => pure p
      | .error e => throwError "λ□ passes: {e}"
    st := st ++ [s!"route=UNCHECKED, forced (etaOps, then the driver's copy of the route, without the guards): {why}",
      s!"natChecks={LcnfProof.PassB.N.natChecks lenv' tb'}"]
    match LcnfProof.PassB.N.passBOut lenv' tb' with
    | .ok o => out := some (lamPure mode o.decls, o.origins, false)
    | .error err => throwError "pass B (N): {err}"
  let some (ds0, origins, checkedRoute) := out | throwError "no program"
  let ds := if pow then addPow ds0 else ds0
  if pow && ds.size != ds0.size then theoremOf := "none (`pow` adds a declaration to the program of the theorem)"
  st := st ++ [s!"lbox_passB_ms={← ms t1}", s!"wcheck={E2E.NatW.wcheck ds}", s!"theorem={theoremOf}",
    s!"hyps_not_computed={"; ".intercalate (if kernel then notComputed else ["(no theorem)"])}",
    s!"lambdapure_decls={ds.size}"]
  return .ok { st, ds, origins, src, ofTheorem := kernel && bad.isEmpty && checkedRoute && ds.size == ds0.size }

/-- **The text of a `hyd` kind**: that of `Route.frontText`, the function of the theorem, where the theorem speaks about the
program; else `Route.text` of the program (LCNF front, `pow`, `force`). -/
def textOf (r : Middle.Inline.Hyd.Route) (o : ProgOut) : Except String String :=
  match (if o.ofTheorem then (r.frontText o.src).map (fun (p : Array (Decl .impure) × String) => p.2) else r.text o.ds) with
  | .ok t => .ok t
  | .error m => .error ("; ".intercalate (List.cons m (gateWhy r o.ds)))

def run (e : Lean.Expr) (mode : String) (kinds : List String) (out : String) (lcnf : Option Name)
    (natext pow : Bool := false) (nocheck : List String := []) (noenv force : Bool := false) (panics : Bool := true)
    (fuel : Option Nat := none) :
    CoreM (List String) := do
  -- the λ□ passes of the first `hyd` kind; the other kinds measure routes without them
  let box := ((kinds.filterMap Middle.Inline.Hyd.Route.ofKind).head?.map (·.box)).getD .off
  let o ← match ← prog e mode lcnf natext pow noenv force (panics := panics) (fuel := fuel) (box := box) with
    | .ok o => pure o
    | .error (st, why) => do
      IO.FS.writeFile (out ++ ".stats") ("\n".intercalate (st ++ [s!"error=refused: {why}"]) ++ "\n")
      throwError "refused: {why}\n(the option `force` writes the text anyway; no theorem holds for it)"
  let mut st := o.st ++ [s!"rc={",".intercalate kinds}"]
  let ds := o.ds
  IO.FS.writeFile (out ++ ".origins")
    ("\n".intercalate (o.origins.map fun (n, org) => s!"{n}\t{originStr org}") ++ "\n")
  let P := PureVeir.Proof.IProg.ofDeclsP (E2E.NatW.wrapDs ds)
  let roots := [LcnfProof.PassB.mainName]
  -- borrow statistics (the signature of `b`)
  let S := PureVeir.Compiler.RCB.inferBorrow P roots
  let fs := PureVeir.Compiler.RCB.reach P roots
  let cntP (S : PureVeir.Compiler.RCB.Sig) (P : PureVeir.Impure.IProg) (fs : List Name) (own : Bool) : Nat :=
    (fs.map fun f => match PureVeir.Compiler.RCB.bodyOf P f with
      | some (d, _) => (d.params.toList.zipIdx.filter fun (p, i) =>
          PureVeir.Compiler.RCB.isObjParam p && S.owned f i == own).length
      | none => 0).sum
  st := st ++ [s!"decls_reached={fs.length}", s!"obj_params_borrowed={cntP S P fs false}",
    s!"obj_params_owned={cntP S P fs true}",
    s!"borrowed_decls={(fs.filter fun f => (((S.flags f).getD []).any (· == false))).take 40}",
    s!"sig={S.map fun (f, fl) => (f, fl)}",
    s!"tail_args={fs.map fun f => (f, match PureVeir.Compiler.RCB.bodyOf P f with
      | some (d, b) => ((PureVeir.Compiler.RCB.tailCalls [] b).map (fun (q : Name × Array (Arg .impure)) =>
          (q.1, q.2.toList.map (fun (a : Arg .impure) => match a with | .fvar y => toString y.name | _ => "_"))),
          (PureVeir.Compiler.RCB.borVars true S f d b).map (fun (y : FVarId) => toString y.name))
      | none => ([], []))}",
    s!"tail_calls={fs.map fun f => (f, match PureVeir.Compiler.RCB.bodyOf P f with
      | some (_, b) => (PureVeir.Compiler.RCB.tailCalls [] b).map (fun (q : Name × Array (Arg .impure)) => q.1)
      | none => ([] : List Name))}"]
  for k in kinds do
    let t3 ← IO.monoMsNow
    let kd := Middle.RouteRR.RcR.kindOf k
    let rt := Middle.Inline.Hyd.Route.ofKind k
    if let some r := rt then
      if r.box != box then throwError "{k}: the kinds of one command must have the same optional λ□ passes"
    let res := match rt with
     | some r => (PureVeir.Proof.RcRlink.emitR Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName
          (Middle.RouteRR.RcR.srcDs (r.ds ds)) r.kind).map fun C => Middle.Inline.Dir.modD r.direct r.natTag r.loops C
     | none => match k with
      | "br0" | "brn0" | "brd0" => PureVeir.Proof.RcRlink.emitR Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName
          (Middle.RouteRR.RcR.srcDs ds) (kd.getD .br)
      | "rc0" => PureVeir.Proof.RcMain.emitRC0 Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName
          (Middle.RouteRR.Rc0.srcDs ds)
      | "rcb0" => PureVeir.Proof.RcBlink.emitRCB0 Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName
          (Middle.RouteRR.Rc0.srcDs ds) true
      | "none" => compileProg P roots
      | "n" => compileProgRCN P roots
      | "nc" => compileProgRCNCount P roots
      | "ni" => (compileProgRCN P roots).map fun (C : PureVeir.Compiler.Compiled) =>
          { C with module := { C.module with funcs := C.module.funcs.map inlineDec } }
      | "b" => compileProgRCB P roots
      | "bc" => compileProgRCBCount P roots
      | "bp" => compileProgRCB P roots (projB := false)
      | "bpc" => compileProgRCBCount P roots (projB := false)
      | _ => .error (.malformed s!"rc kind {k}")
    let f := out ++ "." ++ k
    match res with
    | .error err =>
      IO.FS.writeFile (f ++ ".stats") ("\n".intercalate (st ++ [s!"kind={k}", s!"error=emitter: {err}"]) ++ "\n")
    | .ok C =>
      let check := rt.isSome || kd.isSome || !nocheck.contains k
      let mut sk := st ++ [s!"kind={k}", s!"emit_ms={← ms t3}", s!"mlir_funcs={C.module.funcs.length}",
        s!"closures={C.clos.length}", s!"text_checked={check}"]
      if let some r := rt then
        if r.direct then
          -- the pass reads the module of the emitter, before the jumps and `natTag`
          match PureVeir.Proof.RcRlink.emitR Middle.RouteRR.Rc0.eV LcnfProof.PassB.mainName
              (Middle.RouteRR.RcR.srcDs (r.ds ds)) r.kind with
          | .error _ => pure ()
          | .ok C₀ => match Middle.Inline.Dir.dirWhy C₀ with
            | none => sk := sk ++ ["direct=applied"]
            | some w =>
              sk := sk ++ [s!"direct=NOT applied, the module is the one without the option: {w}"]
              logWarning m!"{f}: the direct calls of closures are not applied: {w}"
      if k == "rc0" then sk := sk ++ [s!"rcCheck0={Middle.RouteRR.Rc0.rcCheck0 ds}"]
      if k == "rcb0" then sk := sk ++ [s!"rcCheckB0={Middle.RouteRR.RcB.rcCheckB0 ds}"]
      let tc ← IO.monoMsNow
      if let some K := kd then sk := sk ++ [s!"rcCheckR0={Middle.RouteRR.RcR.rcCheckR0 K ds}"]
      match (match rt, kd with
        | some r, _ => textOf r o
        | none, some K => Middle.RouteRR.RcR.reuseText K ds
        | none, none => textFor check C) with
      | .error err => sk := sk ++ [s!"error=text: {err.take 300}"]
      | .ok txt =>
        sk := sk ++ [s!"text_ms={← ms tc}", s!"pv_mlir_bytes={txt.utf8ByteSize}"]
        IO.FS.writeFile (f ++ ".pv.mlir") txt
        let t4 ← IO.monoMsNow
        match PureVeirTest.VeirCheck.parseModule txt with
        | .error err => sk := sk ++ [s!"error=VeIR parser: {err.take 300}"]
        | .ok (ctx, op) =>
          let txt2 ← PureVeirTest.VeirCheck.printVeir ctx op
          IO.FS.writeFile (f ++ ".mlir") txt2
          sk := sk ++ [s!"veir_parse_print_ms={← ms t4}", s!"veir_mlir_bytes={txt2.utf8ByteSize}"]
      IO.FS.writeFile (f ++ ".stats") ("\n".intercalate sk ++ "\n")
  return st

syntax (name := rcbEmit) "#rcb_emit " (&"lcnf ")? (&"natext ")? (&"pow ")? (&"noenv ")? (&"force ")? (&"keeppanics ")? (&"fuel " num)? term
  (" mode " str)? (" rc " str)? (&" nocheck " str)? " to " str : command

@[command_elab rcbEmit]
def rcbEmitElab : Elab.Command.CommandElab
  | `(command| #rcb_emit $[lcnf%$l?]? $[natext%$x?]? $[pow%$w?]? $[noenv%$ah?]? $[force%$fo?]? $[keeppanics%$kp?]? $[fuel $fu?]? $t:term
      $[mode $m?]? $[rc $r?]? $[nocheck $u?]? to $f:str) =>
    Elab.Command.liftTermElabM do
    let m := (m?.map (·.getString)).getD "m4"
    let r := (r?.map (·.getString)).getD "hyd"
    let e ← Elab.Term.elabTerm t none
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    try
      let lcnf ← if l?.isSome then do
          let e' ← Meta.mkAuxDefinitionFor (← mkFreshUserName `_perf_target) e
          pure (some e'.getAppFn.constName!)
        else pure none
      let nocheck := ((u?.map (·.getString)).getD "").splitOn ","
      let st ← run e m ((r.splitOn ",").filter (· ≠ "")) f.getString lcnf x?.isSome w?.isSome
        nocheck ah?.isSome fo?.isSome kp?.isNone (fu?.map (·.getNat))
      logInfo m!"{"\n".intercalate st}"
    catch ex =>
      let msg ← ex.toMessageData.toString
      -- a refusal has written its `.stats` with the premises that it computed
      unless msg.startsWith "refused: " do
        IO.FS.writeFile (f.getString ++ ".stats") s!"mode={m}\nrc={r}\nerror={msg}\n"
      logInfo m!"FAILED: {ex.toMessageData}"
  | _ => Elab.throwUnsupportedSyntax

end RCBDriver
