import Middle.Inline.Hyd.ExternRule
import Middle.Inline.Hyd.SourceOrder
import Middle.FrontProg.EqDef
import Middle.LcnfCert.Csimp
import Middle.LcnfCert.Search
import Middle.LcnfCert.Lit.Make
import Middle.LcnfCert.Comps

/-!
# The premises of the LCNF front, computed

`lcnfVeirHyd_text` (`Front.lean`) speaks about a run `LcnfRun chk x` of the LCNF route. `lcnfRun chk x` computes one, or
names the first check that fails; the checks do not run the program. `lcnfInput` makes the input `x` for a declaration
of the environment.
The driver's mode `lcnf` (`Driver.lean`) writes in its statistics whether both succeed.

`lcnfVeirHyd_related` is the theorem for every sound comparison of the two programs. The driver and the command use the comparison by a
certificate (`certComparison`): a search that is not trusted finds the certificate, and `certB` checks it. `lcnfVeirHyd_mode` is the
theorem at the older check `klSimE`, which they no longer use.

**The program without the hypotheses**. `lcnfRun` has two parts. `lcnfPure` compiles the LCNF program and
determines the λpure program. `LcnfPure.run` relates it to the kernel term, and its type says that the run has the same program. So a
text made from `lcnfPure` alone is the text of the theorem whenever the hypotheses hold (`LcnfPure.hyps`), computed or not.
-/

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Inline.Hyd

open Middle.RouteRR.RcM (VBuilt)
open Erasure AsmNat Metalean
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open Middle.FrontProg.Closed
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB)

/-- **The part of a run of the LCNF route that determines the program**: the compiler from the LCNF program to pass B, with its
own checks. What `LcnfRun` has besides relates this program to the kernel term: the typed environment `adeqGen` and the check `chk`,
which take nearly all of the time and do not change the program (`LcnfPure.run`). -/
structure LcnfPure (x : AllInL) (bo : Middle.Red.BoxOpts := .off) where
  F : Name → Option ConstantInfo
  lenv : GlobalDeclarations
  main : LBTerm
  pq' : GlobalDeclarations × LBTerm
  out : LcnfProof.PassB.PassBOut
  checked : lcnfCheckT x.p.toProg = true
  compiled : lcnfCompile x.p.toProg = .ok (F, lenv, main)
  bridge : bridgeChk (F, lenv, main) = true
  passes : Middle.Red.boxRun bo x.kM (lenv, main) = some pq'
  frontOK : LBoxNat.frontCheckS (lenv, main) = true
  natOK : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true
  passB : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out

/-- The λpure program of the LCNF route. -/
def LcnfPure.ds {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) : Array (Decl .impure) := m4Ds b.out.decls

/-- What `lcnfCheckT` refuses, for a message: the first function whose LCNF code it does not accept. No theorem uses it. -/
def checkRefusal (p : LcnfProg) : String :=
  let S := Typed.sigOf (findConst p.pc.decls) p.comps
  let bad (e : Name × Option (Decl .pure)) : Option String := match e.2 with
    | none => if LcnfProof.Checked.fragEntry e && LcnfProof.Checked.compEntry p.pc e true then none
      else some s!"`{e.1}` has no code in Lean's compiler, and is not one of the operations of `Nat` that the theorem knows"
    | some d => match d.value with
      | .extern _ => some s!"`{e.1}` is implemented in C (`@[extern]`), and the theorem has no model of it"
      | .code _ =>
        if !(LcnfProof.Checked.fragEntry e && LcnfProof.Checked.compEntry p.pc e true) then
          some s!"the code of `{e.1}` has a construct that the theorem does not cover, for instance a literal that is not of type `Nat`"
        else if !Typed.checkDecl S d then some s!"the code of `{e.1}` does not pass the type check for the types that the theorem covers"
        else none
  match p.comps.flatten.findSome? bad with
  | some m => m
  | none => "the declarations of the program: an inductive type, a constructor or a name"

/-- **The LCNF route up to pass B, without the relation to the kernel term**, or the name of the first step that fails. `bo` selects the
optional λ□ passes; without it there are none. -/
def lcnfPure (x : AllInL) (bo : Middle.Red.BoxOpts := .off) : Except String (LcnfPure x bo) :=
  if hk : lcnfCheckT x.p.toProg = true then
    match hf : lcnfCompile x.p.toProg with
    | .error e => .error s!"lcnfCompile: {e.describe}"
    | .ok (F, lenv, main) =>
      if hb : bridgeChk (F, lenv, main) = true then
        match hm : Middle.Red.boxRun bo x.kM (lenv, main) with
        | none => .error "m4Prog"
        | some pq' =>
          if hc : LBoxNat.frontCheckS (lenv, main) = true then
            if hn : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true then
              match ho : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 with
              | .error _ => .error "passBOut"
              | .ok out => .ok ⟨F, lenv, main, pq', out, hk, hf, hb, hm, hc, hn, ho⟩
            else .error "natChecks"
          else .error "frontCheckS"
      else .error "bridgeChk"
  else .error s!"lcnfCheckT: {checkRefusal x.p.toProg}"

/-- The typed environment of the kernel term, and the λ□ program of the eraser for it. -/
structure LcnfTyped (x : AllInL) where
  a : AdeqOKB x.s
  lenvE : GlobalDeclarations
  tb : LBTerm
  erased : Erased a lenvE tb

/-- The λ□ program of the kernel term: that of the kernel front, or, if it refuses the program and there is a literal above its limit, the one with
such literals in binary (`Lit.litRun?`). `fs` are the fuels of the type checker. -/
def lcnfErased (fs : List Nat) (x : AllInL) (a : AdeqOKB x.s) : Except String (LcnfTyped x) :=
  match he : Pipeline.frontCompile a.1.front with
  | .ok (lenvE, tb) => .ok ⟨a, lenvE, tb, .front he⟩
  | .error e =>
    if (LcnfGen.Lit.sourceLits x.s).isEmpty then .error s!"frontCompile: {e.describe}" else
    match LcnfGen.Lit.litRun? fs a.1 a.2.2.2.2.2 LcnfGen.Lit.litName with
    | .error e => .error e
    | .ok r => .ok ⟨a, r.C, r.tb, .literals r rfl rfl⟩

/-- `LcnfTyped`, computed, or the name of the step that fails. It takes most of the time, so it is computed once for all comparisons. With
`old := false` the older `adeqGen`, which has no bound on its work, is not asked. -/
def lcnfTyped (x : AllInL) (old : Bool := true) : Except String (LcnfTyped x) :=
  -- `adeqGenD` compares typed terms without computing their types, and a literal is not written as a numeral. `adeqGen` is asked only where it fails,
  -- and the message is that of `adeqGenD`.
  let a? : Except String (AdeqOKB x.s) := match LcnfGen.adeqGenD (List.cons x.k List.nil) x.s with
    | .ok a => .ok a
    -- no typed environment has `Acc` (`EraseProof/MachineEnv/AccBlock.lean`)
    | .error e => if !old || e.startsWith "block Acc:" then .error e else match adeqGen x.k x.tk x.s with
      | .ok a => .ok a.toB
      | .error _ => .error e
  match a? with
  | .error e => .error s!"adeqGen: {e}"
  | .ok a => lcnfErased (List.cons x.k List.nil) x a

/-- The run with the check `chk` that relates the two programs, if it accepts them. The run has the λpure program of `b`. -/
def LcnfPure.relate {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (t : LcnfTyped x)
    (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) : Option {o : LcnfRun chk x bo // o.ds = b.ds} :=
  if hr : chk t.lenvE t.tb x.p.toProg = true then
    some ⟨⟨t.a, t.lenvE, t.tb, b.F, b.lenv, b.main, b.pq', b.out, t.erased, b.checked, b.compiled, b.bridge, b.passes, b.frontOK,
      b.natOK, b.passB, hr⟩, rfl⟩
  else none

/-- The message when no check relates the two programs. -/
def notRelated : String := "certB: no certificate"

/-- **The rest of the run**: the typed environment of the kernel term and the check that relates its program to the LCNF program.
The run has the λpure program of `b`. -/
def LcnfPure.run {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) :
    Except String {o : LcnfRun chk x bo // o.ds = b.ds} := do
  match b.relate (← lcnfTyped x) chk with
  | some o => .ok o
  | none => .error notRelated

/-- **The run of the LCNF route up to pass B, computed**, or the name of the first step that fails. -/
def lcnfRun (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) (x : AllInL)
    (bo : Middle.Red.BoxOpts := .off) : Except String (LcnfRun chk x bo) :=
  match lcnfPure x bo with
  | .error e => .error e
  | .ok b => (b.run chk).map (·.1)

/-- **A comparison of the kernel front's program with the LCNF program**: a sound check, with its name for `validate`. The search for a
certificate may give the check, so it can depend on the program. -/
structure Comparison where
  name : String
  chk : GlobalDeclarations → LBTerm → LcnfProg → Bool
  sound : RunSound chk

/-- The comparison by a certificate: a search that is not trusted finds it, and `certB` checks it. A failed search gives the first call for which it has
no step. The kernel term may call a copy `g._repl` of a function `g` of the LCNF program (`Repl.lean`). -/
def certComparison (src : Check.LcnfSrc) (lenvE : GlobalDeclarations) (tb : LBTerm) : CoreM (Except String Comparison) := do
  let (r, _) ← LcnfGen.Search.find lenvE tb src.toProg.prog (src.comps.flatten.filterMap (·.2)) src.f none (strict := true)
    (copy := fun g => some (.str g "_repl"))
  return r.map fun c => ⟨"certB", LcnfGen.certB c, LcnfGen.runSound_certB c⟩

/-- A run of the LCNF route with the comparison that accepted the two programs. -/
structure LcnfRelated (x : AllInL) (bo : Middle.Red.BoxOpts) where
  cmp : Comparison
  run : LcnfRun cmp.chk x bo

/-- The typed environment of the kernel term. -/
abbrev LcnfRelated.a {x : AllInL} {bo : Middle.Red.BoxOpts} (o : LcnfRelated x bo) : AdeqOKB x.s := o.run.a

/-- The λpure program of the LCNF route. -/
abbrev LcnfRelated.ds {x : AllInL} {bo : Middle.Red.BoxOpts} (o : LcnfRelated x bo) : Array (Decl .impure) := o.run.ds

/-- The computed hypotheses of `lcnfVeirHyd_related` for the program of `b`: a run of the route with that program, and the two
checks. -/
abbrev LcnfPure.Hyps {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) : Type :=
  {o : LcnfRelated x bo // o.ds = b.ds ∧ natDeclB x.s.P = true ∧ wcheck o.ds = true}

/-- **The computed hypotheses of `lcnfVeirHyd_related`**, or the name of the first that fails. The driver and the command `#hydropus`
call this function. `old`: see `lcnfTyped`. -/
def LcnfPure.hyps {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (old : Bool := true) : CoreM (Except String b.Hyps) := do
  if hN : natDeclB x.s.P = true then
    if hw : wcheck b.ds = true then
      match lcnfTyped x old with
      | .error e => return .error e
      | .ok t =>
        match ← certComparison x.p t.lenvE t.tb with
        | .error e => return .error s!"{notRelated}. The search stops here: {e}"
        | .ok c => match b.relate t c.chk with
          | some ⟨o, ho⟩ => return .ok ⟨⟨c, o⟩, ho, hN, by rw [LcnfRelated.ds, ho]; exact hw⟩
          | none => return .error s!"{notRelated}. The search gives one that `certB` does not accept"
    else return .error "wcheck"
  else return .error "natDeclB"

/-- **The front `.compiler` and the text of the command**, for all options of the route and every sound comparison. -/
theorem lcnfVeirHyd_related {x : AllInL} {bo : Middle.Red.BoxOpts} {o : LcnfRelated x bo} (hN : natDeclB x.s.P = true)
    (hw : wcheck o.ds = true) {r : Route} {txt : String} (ht : r.text o.ds = .ok txt) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct o.ds q n :=
  fun v n hev hv => Route.text_correct (o.run.pure o.cmp.sound hN v n hev hv) hw ht

/-- **`lcnfVeirHyd_mode` for all options of the route.** -/
theorem lcnfVeirHyd_mode_route {x : AllInL} {bo : Middle.Red.BoxOpts} {o : LcnfRun Middle.KlSim.klSimE x bo} (hN : natDeclB x.s.P = true)
    (hw : wcheck o.ds = true) {r : Route} {txt : String} (ht : r.text o.ds = .ok txt) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct o.ds q n :=
  lcnfVeirHyd_related (o := ⟨⟨"klSimE", _, runSound_klSimE⟩, o⟩) hN hw ht

/-- **`lcnfVeirHyd_text` at the check of the driver.** -/
theorem lcnfVeirHyd_mode {x : AllInL} {bo : Middle.Red.BoxOpts} {o : LcnfRun Middle.KlSim.klSimE x bo} (hN : natDeclB x.s.P = true)
    (hw : wcheck o.ds = true) {txt : String} (ht : Route.text {} o.ds = .ok txt) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      ∃ q : VBuilt, txt = q.C.module.print ∧ Route.Correct {} o.ds q n :=
  lcnfVeirHyd_text runSound_klSimE o hN hw ht

/-! ## The input for a declaration of the environment -/

/-- The inductive type to whose block a constant belongs. -/
def blockOf (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | some (.inductInfo iv) => some iv.name
  | some (.ctorInfo cv) => some cv.induct
  | some (.recInfo rv) => rv.all.head?
  | _ => none

/-- The closure of a constant in the order of the checker, oldest first: that of the kernel front (`SourceOrder.visitSrc`). -/
def srcVisit (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit :=
  SourceOrder.visitSrc (EnvView.ofEnvironment env) n

/-- **The input of the LCNF route for the declaration `f`** with its LCNF components: on the kernel side the constant `f` in
unary arithmetic without `@[extern]`, on the other side its LCNF program with the configuration of `lcnfCompile`. The `@[extern]` constants that
`ExternRule` compiles as Lean defines them are not external on that side either. If the definitions have literals above the limit of the eraser, the
declarations of the kernel side have besides a definition with each of them as its value (`Lit.withLits`). -/
def lcnfInput (env : Environment) (comps : List FromLCNF.Component) (f : Name) (k : Nat := 300) : AllInL :=
  let ((), (_, order)) := (srcVisit env f).run ({}, #[])
  let s : FrontSrc := ⟨order.toList.reverse, EnvView.ofEnvironment env, { nat := .peano, extern := .preferLogical },
    .const f List.nil⟩
  let s := LcnfGen.Lit.withLits s
  let decls := LcnfProof.Checked.declsOf env comps
  let logical := RCBDriver.ExternRule.logical env
  let pc : PureCtx := ⟨decls, LcnfProof.Checked.viewOf decls ((LcnfProof.Checked.externsOf env comps decls).filter (!logical ·))⟩
  ⟨s, ⟨fun _ => false, fun _ => none, fun _ _ => True, pc, comps, f, 0, 0⟩, k, k, 3, 2 ^ 40, 0⟩

/-- A declaration's input of the LCNF route, with the part of the run that determines its program. -/
structure LcnfProgram where
  x : AllInL
  /-- The optional λ□ passes. -/
  box : Middle.Red.BoxOpts
  run : LcnfPure x box

/-- The same program with another kernel term, `s`, for the check that relates the two. The λpure program does not depend on the kernel term. -/
def LcnfProgram.withSource (P : LcnfProgram) (s : FrontSrc) : LcnfProgram :=
  ⟨{ P.x with s }, P.box, ⟨P.run.F, P.run.lenv, P.run.main, P.run.pq', P.run.out, P.run.checked, P.run.compiled, P.run.bridge, P.run.passes,
    P.run.frontOK, P.run.natOK, P.run.passB⟩⟩

/-- The environment with Lean's theorems `f.eq_def` for the recursive functions that `n` reaches, if `n` reaches a nested type. Lean makes these theorems on
demand, and the check of the compiled bodies (`NestFront.eqnsB`) reads them in the view of the program. Where Lean makes none, the check fails. -/
def withEqns (n : Name) : CoreM Environment := do
  let env ← getEnv
  let ((), (_, order)) := (srcVisit env n).run ({}, #[])
  let nested (c : Name) : Bool := match env.find? c with
    | some (.inductInfo iv) => iv.numNested != 0
    | _ => false
  if order.any nested then
    for f in order do
      if env.contains (Compiler.mkUnsafeRecName f) then
        discard <| tryCatchRuntimeEx (Middle.FrontProg.EqDef.eqDefName? f).run' fun _ => pure none
  getEnv

/-- **The program of the LCNF route for the declaration `n`**, or the name of the first step that fails. The driver and the command
`#hydropus` call this function; `LcnfPure.hyps` computes the hypotheses of the theorem for its result. `k` is the fuel of the typed
environment in these hypotheses, and does not change the program. `box` selects the optional λ□ passes, those of the route. The LCNF code is Lean's, with
other names for functions that have the name of an operation of the semantics (`ownNames`). If the typed check refuses its type annotations, they get another
form (`propComp`); they are erased. -/
def lcnfProgram (n : Name) (k : Nat := 300) (box : Middle.Red.BoxOpts := {}) : CoreM (Except String LcnfProgram) := do
  let env ← withEqns n
  let logical := RCBDriver.ExternRule.logical env
  let comps ← FromLCNF.componentsBy (RCBDriver.ExternRule.fetch logical) { intCtors := true } n
  RCBDriver.ExternRule.checkCircular logical (comps.map (·.map (·.1)))
  let comps := LcnfGen.Expand.ownNames comps
  let program (comps : List FromLCNF.Component) : Except String LcnfProgram :=
    let x := lcnfInput env comps n k
    match lcnfPure x box with
    | .error e => .error e
    | .ok b => .ok ⟨x, box, b⟩
  return match program comps with
    | .ok P => .ok P
    | .error e => match program (comps.map (LcnfGen.Expand.propComp env)) with
      | .ok P => .ok P
      | .error _ => .error e

end Middle.Inline.Hyd
