import Middle.Inline.Hyd.Front

/-!
# The premises of the LCNF front, computed

`lcnfVeirHyd_text` (`Front.lean`) speaks about a run `LcnfRun chk x` of the LCNF route. `lcnfRun chk x` computes one, or
names the first check that fails; the checks do not run the program. `lcnfInput` makes the input `x` for a declaration
of the environment.
The driver's mode `lcnf` (`Driver.lean`) writes in its statistics whether both succeed.

`lcnfVeirHyd_mode` is `lcnfVeirHyd_text` at the check `klSimE`, the one that the driver uses.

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
open Middle.RouteRR.RcR (BudgetR)
open Erasure AsmNat Metalean
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open Middle.FrontProg.Closed
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB)

/-- **The part of a run of the LCNF route that determines the program**: the compiler from the LCNF program to pass B, with its
own checks. What `LcnfRun` has besides relates this program to the kernel term: the typed environment `adeqGen` and the check `chk`,
which take nearly all of the time and do not change the program (`LcnfPure.run`). -/
structure LcnfPure (x : AllInL) where
  F : Name → Option ConstantInfo
  lenv : GlobalDeclarations
  main : LBTerm
  pq' : GlobalDeclarations × LBTerm
  out : LcnfProof.PassB.PassBOut
  checked : lcnfCheckT x.p.toProg = true
  compiled : lcnfCompile x.p.toProg = .ok (F, lenv, main)
  bridge : bridgeChk (F, lenv, main) = true
  passes : M4.m4Prog x.kM (lenv, main) = some pq'
  frontOK : LBoxNat.frontCheckS (lenv, main) = true
  natOK : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true
  passB : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out

/-- The λpure program of the LCNF route. -/
def LcnfPure.ds {x : AllInL} (b : LcnfPure x) : Array (Decl .impure) := m4Ds b.out.decls

/-- **The LCNF route up to pass B, without the relation to the kernel term**, or the name of the first step that fails. -/
def lcnfPure (x : AllInL) : Except String (LcnfPure x) :=
  if hk : lcnfCheckT x.p.toProg = true then
    match hf : lcnfCompile x.p.toProg with
    | .error _ => .error "lcnfCompile"
    | .ok (F, lenv, main) =>
      if hb : bridgeChk (F, lenv, main) = true then
        match hm : M4.m4Prog x.kM (lenv, main) with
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
  else .error "lcnfCheckT"

/-- **The rest of the run**: the typed environment of the kernel term and the check that relates its program to the LCNF program.
The run has the λpure program of `b`. -/
def LcnfPure.run {x : AllInL} (b : LcnfPure x) (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) :
    Except String {o : LcnfRun chk x // o.ds = b.ds} :=
  match adeqGen x.k x.tk x.s with
  | .error e => .error s!"adeqGen: {e}"
  | .ok a =>
    match he : Pipeline.frontCompile a.1.front with
    | .error _ => .error "frontCompile"
    | .ok (lenvE, tb) =>
      if hr : chk lenvE tb x.p.toProg = true then
        .ok ⟨⟨a, lenvE, tb, b.F, b.lenv, b.main, b.pq', b.out, he, b.checked, b.compiled, b.bridge, b.passes, b.frontOK,
          b.natOK, b.passB, hr⟩, rfl⟩
      else .error "chk: the kernel front's program and the LCNF program are not related"

/-- **The run of the LCNF route up to pass B, computed**, or the name of the first step that fails. -/
def lcnfRun (chk : GlobalDeclarations → LBTerm → LcnfProg → Bool) (x : AllInL) : Except String (LcnfRun chk x) :=
  match lcnfPure x with
  | .error e => .error e
  | .ok b => (b.run chk).map (·.1)

/-- The computed hypotheses of `lcnfVeirHyd_mode` for the program of `b`: a run of the route with that program, and the two
checks. -/
abbrev LcnfPure.Hyps {x : AllInL} (b : LcnfPure x) : Type :=
  {o : LcnfRun Middle.KlSim.klSimE x // o.ds = b.ds ∧ natDeclB x.s.P = true ∧ wcheck o.ds = true}

/-- **The computed hypotheses of `lcnfVeirHyd_mode`**, or the name of the first that fails. The driver and the command `#hydropus`
call this function. -/
def LcnfPure.hyps {x : AllInL} (b : LcnfPure x) : Except String b.Hyps :=
  if hN : natDeclB x.s.P = true then
    if hw : wcheck b.ds = true then
      match b.run Middle.KlSim.klSimE with
      | .error e => .error e
      | .ok ⟨o, ho⟩ => .ok ⟨o, ho, hN, ho ▸ hw⟩
    else .error "wcheck"
  else .error "natDeclB"

/-- **`lcnfVeirHyd_mode` for all options of the route.** -/
theorem lcnfVeirHyd_mode_route {x : AllInL} {o : LcnfRun Middle.KlSim.klSimE x} (hN : natDeclB x.s.P = true)
    (hw : wcheck o.ds = true) {r : Route} {txt : String} (ht : r.text o.ds = .ok txt) (hcost : BudgetR (r.ds o.ds)) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      (∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct o.ds q (n % 2 ^ 63)) ∨ Overflow63N x.p.toProg := by
  intro v n hev hv
  rcases o.pure runSound_klSimE hN v n hev hv with hm | hov
  · exact .inl (Route.text_correct hm hw ht hcost)
  · exact .inr hov

/-- **`lcnfVeirHyd_text` at the check of the driver.** -/
theorem lcnfVeirHyd_mode {x : AllInL} {o : LcnfRun Middle.KlSim.klSimE x} (hN : natDeclB x.s.P = true)
    (hw : wcheck o.ds = true) {txt : String} (ht : Route.text {} o.ds = .ok txt) (hcost : BudgetR (Route.ds {} o.ds)) :
    ∀ v n, SrcEval (evalEnvOf x.s.view x.s.cfg x.s.P) (SrcConv o.a.1.E o.a.1.B List.nil) x.s.e v → IsNatVal v n →
      (∃ q : VBuilt, txt = q.C.module.print ∧ Route.Correct {} o.ds q (n % 2 ^ 63)) ∨ Overflow63N x.p.toProg :=
  lcnfVeirHyd_text runSound_klSimE o hN hw ht hcost

/-! ## The input for a declaration of the environment -/

/-- The constants of a declaration's type and value and of its `_unsafe_rec` version, without itself. -/
def srcDeps (env : Environment) (ci : ConstantInfo) : List Name :=
  let pre : List Name := match env.find? (ci.name ++ `_unsafe_rec) with
    | some u => (u.value?.map (·.getUsedConstants.toList)).getD []
    | none => []
  let base := ci.type.getUsedConstants.toList ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
  (base ++ pre.map fun c => (Compiler.isUnsafeRecName? c).getD c).filter (· != ci.name)

/-- The inductive type to whose block a constant belongs. -/
def blockOf (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | some (.inductInfo iv) => some iv.name
  | some (.ctorInfo cv) => some cv.induct
  | some (.recInfo rv) => rv.all.head?
  | _ => none

/-- The closure of a constant in the order of the checker, oldest first. -/
partial def srcVisit (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  let n := (blockOf env n).getD n
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match env.find? n with
  | some (.inductInfo iv) =>
    let members : List Name := iv.name :: iv.ctors ++ [mkRecName iv.name]
    for m in members do
      if let some ci := env.find? m then
        for d in srcDeps env ci do
          if !members.contains d then srcVisit env d
    modify fun (s, a) => (s, ((a.push iv.name).append iv.ctors.reverse.toArray).push (mkRecName iv.name))
  | some ci =>
    for d in srcDeps env ci do srcVisit env d
    modify fun (s, a) => (s, a.push n)
  | none => pure ()

/-- **The input of the LCNF route for the declaration `f`** with its LCNF components: on the kernel side the constant `f` in
unary arithmetic without `@[extern]`, on the other side its LCNF program with the configuration `{}` of `lcnfCompile`. -/
def lcnfInput (env : Environment) (comps : List FromLCNF.Component) (f : Name) (k : Nat := 300) : AllInL :=
  let ((), (_, order)) := (srcVisit env f).run ({}, #[])
  let s : FrontSrc := ⟨order.toList.reverse, EnvView.ofEnvironment env, { nat := .peano, extern := .preferLogical },
    .const f List.nil⟩
  let decls := LcnfProof.Checked.declsOf env comps
  let pc : PureCtx := ⟨decls, LcnfProof.Checked.viewOf decls (LcnfProof.Checked.externsOf env comps decls)⟩
  ⟨s, ⟨fun _ => false, fun _ => none, fun _ _ => True, pc, comps, f, 0, 0⟩, k, k, 3, 2 ^ 40, 0⟩

/-- A declaration's input of the LCNF route, with the part of the run that determines its program. -/
structure LcnfProgram where
  x : AllInL
  run : LcnfPure x

/-- **The program of the LCNF route for the declaration `n`**, or the name of the first step that fails. The driver and the command
`#hydropus` call this function; `LcnfPure.hyps` computes the hypotheses of the theorem for its result. `k` is the fuel of the typed
environment in these hypotheses, and does not change the program. -/
def lcnfProgram (n : Name) (k : Nat := 300) : CoreM (Except String LcnfProgram) := do
  let comps ← FromLCNF.componentsOf .base {} n
  let x := lcnfInput (← getEnv) comps n k
  return match lcnfPure x with
    | .error e => .error e
    | .ok b => .ok ⟨x, b⟩

end Middle.Inline.Hyd
