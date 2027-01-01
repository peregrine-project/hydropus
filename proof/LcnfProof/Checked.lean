import LcnfProof.Checked.Checks
import LcnfProof.Checked.KernelValue
import LeanToLambdaBox

/-!
# `#erase_lcnf_checked` and `#erase_lcnf_certify`

`#erase_lcnf_checked f`, for a declaration `f` without parameters: computes the components of `f`
as `#erase_lcnf` does (`componentsOf .base {}`), the declarations that the translation and the
hypotheses consult (`declsOf`: `Nat`, `Bool`, `Decidable`, and the inductives that the code
cases on, projects from, or builds, with their mutual blocks and constructors), and a view
(`viewOf`: `@[extern]` as in the environment, for the constants of the components and the
constructors). It runs `eraseLcnfPure`, checks that the printed program equals that of `#erase_lcnf`
(`eraseDecl` on the whole environment), evaluates the checks of `LcnfProof.Checked.checkAll` one
by one, and runs the typed semantics `evalDeclT` with the clock `checkedFuel`. If everything
passes it prints the λ□ program as `#erase_lcnf` prints it; otherwise it reports an error that
names each failing hypothesis of `erase_lcnf_correct`.

The verdict is backed by `LcnfProof.Checked.checked_correct`: the checks are the Boolean functions
that the theorem takes as hypotheses (each with a soundness lemma `check_X_sound`).

`#erase_lcnf_certify f` additionally adds, when the checks pass,
* `f.lcnf_decls`, `f.lcnf_comps`, `f.lcnf_pc`, `f.lcnf_value` (the data, as terms);
* `f.lcnf_check : checkAll f.lcnf_pc f.lcnf_comps f = true`, `f.lcnf_typed : evalDeclT … = .ok
  f.lcnf_value`, `f.lcnf_fo : firstOrderB f.lcnf_value = true`, each with the proof `rfl`
  (`Eq.refl`, checked by the kernel's evaluation);
* `f.lcnf_correct`: the statement of `checked_correct` for these data, with the success of the
  translation as the only hypothesis (the `HashMap` of the translation state is opaque to the
  kernel).
-/

open Lean Meta Elab Command Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Checked

/-! ## The data of a program -/

/-- The inductives that the code mentions: `cases`, projections, constructor applications. -/
partial def codeInds (env : Environment) (acc : Array Name) : Code .pure → Array Name
  | .let d k =>
    let acc := match d.value with
      | .proj tn .. => acc.push tn
      | .const c .. => match env.find? c with
        | some (.ctorInfo ci) => acc.push ci.induct
        | _ => acc
      | _ => acc
    codeInds env acc k
  | .fun d k _ => codeInds env (codeInds env acc d.value) k
  | .jp d k => codeInds env (codeInds env acc d.value) k
  | .cases c => c.alts.foldl (fun acc a => codeInds env acc (altParts a).2) (acc.push c.typeName)
  | _ => acc

/-- The declarations of the program: for each inductive (seeds `Nat`, `Bool`, `Decidable`, then
those of the code), the members of its mutual block, each followed by its constructors. -/
def declsOf (env : Environment) (comps : List Component) : List ConstantInfo := Id.run do
  let mut inds : Array Name := #[``Nat, ``Bool, ``Decidable]
  for (_, d?) in comps.flatten do
    if let some { value := .code c, .. } := d? then
      inds := codeInds env inds c
  let mut seen : Array Name := #[]
  let mut out : Array ConstantInfo := #[]
  for n in inds do
    let some (.inductInfo iv) := env.find? n | continue
    for m in iv.all do
      if seen.contains m then continue
      seen := seen.push m
      let some ci@(.inductInfo ivm) := env.find? m | continue
      out := out.push ci
      for c in ivm.ctors do
        if let some cc := env.find? c then out := out.push cc
  return out.toList

/-- The `@[extern]` constants among the constants of the components and the constructors. -/
def externsOf (env : Environment) (comps : List Component) (decls : List ConstantInfo) :
    List Name :=
  (comps.flatten.map (·.1) ++ decls.map (·.name)).filter (Lean.isExtern env)

/-- The view: `@[extern]` for the names of `externs`; no inline or `implemented_by` attributes. -/
def viewOf (decls : List ConstantInfo) (externs : List Name) : EnvView where
  find? := findConst decls
  isExtern n := externs.contains n
  inlineAttr? _ := none
  implementedBy? _ := none

/-- The clock of the typed semantics. -/
def checkedFuel : Nat := 1000000

/-! ## Running the checks -/

/-- The checks, each with the hypothesis it establishes. -/
def namedChecks (pc : PureCtx) (comps : List Component) (f : Name) : List (String × Bool) :=
  [("hfrag (InFragment)", checkFrag comps), ("hE (EnvWf)", checkEnv pc),
   ("hC (CompsOk)", checkComps pc comps), ("hNP (NoPure)", checkNoPure comps),
   ("hbool", checkBool pc), ("hdec", checkDec pc), ("hlast", checkLast comps f),
   ("hnc", checkNc pc f), ("hinj", checkInj pc comps), ("hblk", checkBlk pc comps),
   ("hBR", checkBR pc comps), ("hProp", checkProp pc comps)]

/-- The result of the checks on a program. -/
structure Outcome where
  pc : PureCtx
  externs : List Name
  comps : List Component
  failures : Array String
  passed : Array String
  value : Option Val
  program : Option String
  /-- `#erase_lcnf` run in the command's context prints another program. -/
  hereDiffers : Bool

def errStr : EraseError → String
  | .outOfFragment w => s!"out of the fragment: {w}"
  | .nameCollision a b => s!"name collision: {a}, {b}"
  | .fuel site => s!"out of fuel at {site}"
  | .failed m => m

/-- Compute the data and run the checks of `f`. -/
def runChecks (f : Name) : CoreM Outcome := do
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let decls := declsOf env comps
  let externs := externsOf env comps decls
  let pc : PureCtx := ⟨decls, viewOf decls externs⟩
  let mut failures : Array String := #[]
  let mut passed : Array String := #[]
  let lenv? : Option GlobalDeclarations := match eraseLcnfPure pc {} .base comps f with
    | .ok (.untyped lenv _, _) => some lenv
    | _ => none
  let hasBlock (n : Name) : String := match lenv? with
    | some lenv => if lenv.any (·.1 == mutualBlockKername [n]) then "yes" else "no"
    | none => "?"
  for (n, b) in namedChecks pc comps f do
    if b then passed := passed.push n
    else if n == "hBR" then
      let bs := (comps.flatten.map (·.1)).filter (· ∈ Sim.boolBuiltins)
      failures := failures.push s!"hBR (builtins {bs}; Bool met: \
        {ctorMetB pc comps ``Bool.false ``Bool}, Decidable met: \
        {ctorMetB pc comps ``Decidable.intro ``Decidable}; the λ□ environment has Bool: \
        {hasBlock ``Bool}, Decidable: {hasBlock ``Decidable})"
    else failures := failures.push n
  let F := findConst decls
  let mut value := none
  match Sim.evalDeclT F (progOfComps F comps) checkedFuel f with
  | .ok v =>
    if firstOrderB v then
      value := some v
      passed := passed.push "hTyped"
    else failures := failures.push "hTyped (the value is not first order)"
  | .stuck => failures := failures.push "hTyped (the typed semantics is stuck)"
  | .timeout => failures := failures.push "hTyped (the typed semantics ran out of clock)"
  let mut program := none
  let mut hereDiffers := false
  match eraseLcnfPure pc {} .base comps f with
  | .ok (p@(.untyped _ (some _)), _) =>
    let s := (Serialize.to_sexpr p).toString
    let msgs := (← get).messages
    -- `eraseDecl` with fresh variables that cannot collide with the `_uniq.N` of the LCNF code
    let ngen ← getNGen
    setNGen { namePrefix := `_lcnf_checked }
    let core ← try some <$> eraseDecl f .base {} catch _ => pure none
    setNGen ngen
    -- `eraseDecl` in the context of the command, as `#erase_lcnf` runs it
    let here ← try some <$> eraseDecl f .base {} catch _ => pure none
    modify fun st => { st with messages := msgs }
    if let some h := here then
      if (Serialize.to_sexpr h).toString != s then
        hereDiffers := true
    match core with
    | some core =>
      if (Serialize.to_sexpr core).toString == s then
        program := some s
        passed := passed.push "hTrans"
      else
        let c := (Serialize.to_sexpr core).toString
        let i := (List.range (min s.length c.length)).find? (fun i => s.toList[i]! != c.toList[i]!)
        let i := i.getD (min s.length c.length)
        failures := failures.push
          s!"hTrans (the pure translation differs from #erase_lcnf at {i}: {(s.drop (i - 40)).take 120} vs {(c.drop (i - 40)).take 120})"
    | none => failures := failures.push "hTrans (#erase_lcnf fails)"
  | .ok _ => failures := failures.push "hTrans (no main term)"
  | .error e => failures := failures.push s!"hTrans (the translation fails: {errStr e})"
  return { pc, externs, comps, failures, passed, value, program, hereDiffers }

/-- The constant of the command's argument. -/
def targetOf (id : Lean.Ident) : CoreM Name := do
  let n ← realizeGlobalConstNoOverload id
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do throwError "{n} is universe polymorphic"
  return n

elab "#erase_lcnf_checked " id:ident : command => liftTermElabM do
  let f ← targetOf id
  let o ← runChecks f
  if o.hereDiffers then
    logWarning m!"#erase_lcnf_checked: {f}: `eraseDecl` run in this command's context (as \
      `#erase_lcnf` runs it) gives another program: its fresh variables collide with the LCNF \
      variables `_uniq.N`; the comparison uses fresh variables `_lcnf_checked.N`"
  if o.failures.isEmpty then
    if let some s := o.program then logInfo s
  else
    throwError "#erase_lcnf_checked: {f}: failing hypotheses: {String.intercalate "; " o.failures.toList}"

/-! ## Quoting the data -/

def qPure : Expr := mkConst ``Purity.pure
def qPureRfl : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Purity) qPure

def qLevel : Level → MetaM Expr
  | .zero => pure (mkConst ``Level.zero)
  | .succ l => return mkApp (mkConst ``Level.succ) (← qLevel l)
  | .max a b => return mkApp2 (mkConst ``Level.max) (← qLevel a) (← qLevel b)
  | .imax a b => return mkApp2 (mkConst ``Level.imax) (← qLevel a) (← qLevel b)
  | .param n => return mkApp (mkConst ``Level.param) (toExpr n)
  | .mvar _ => throwError "cannot quote a level metavariable"

def qList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

def qArray (ty : Expr) (xs : Array Expr) : Expr :=
  mkApp2 (mkConst ``Array.mk [0]) ty (qList ty xs.toList)

def qBI : BinderInfo → Expr
  | .default => mkConst ``BinderInfo.default
  | .implicit => mkConst ``BinderInfo.implicit
  | .strictImplicit => mkConst ``BinderInfo.strictImplicit
  | .instImplicit => mkConst ``BinderInfo.instImplicit

partial def qExpr : Expr → MetaM Expr
  | .bvar i => return mkApp (mkConst ``Expr.bvar) (toExpr i)
  | .fvar x => return mkApp (mkConst ``Expr.fvar) (toExpr x)
  | .mvar _ => throwError "cannot quote a metavariable"
  | .sort l => return mkApp (mkConst ``Expr.sort) (← qLevel l)
  | .const n us => do
    let qus := qList (mkConst ``Level) (← us.mapM qLevel)
    return mkApp2 (mkConst ``Expr.const) (toExpr n) qus
  | .app f a => return mkApp2 (mkConst ``Expr.app) (← qExpr f) (← qExpr a)
  | .lam n t b bi => return mkApp4 (mkConst ``Expr.lam) (toExpr n) (← qExpr t) (← qExpr b) (qBI bi)
  | .forallE n t b bi =>
    return mkApp4 (mkConst ``Expr.forallE) (toExpr n) (← qExpr t) (← qExpr b) (qBI bi)
  | .letE n t v b nd =>
    return mkApp5 (mkConst ``Expr.letE) (toExpr n) (← qExpr t) (← qExpr v) (← qExpr b) (toExpr nd)
  | .lit l => return mkApp (mkConst ``Expr.lit) (toExpr l)
  | .mdata .. => throwError "cannot quote metadata"
  | .proj s i e => return mkApp3 (mkConst ``Expr.proj) (toExpr s) (toExpr i) (← qExpr e)

def qArg : Arg .pure → MetaM Expr
  | .erased => pure (mkApp (mkConst ``Arg.erased) qPure)
  | .fvar x => pure (mkApp2 (mkConst ``Arg.fvar) qPure (toExpr x))
  | .type e _ => return mkApp3 (mkConst ``Arg.type) qPure (← qExpr e) qPureRfl

def qArgs (as : Array (Arg .pure)) : MetaM Expr :=
  return qArray (mkApp (mkConst ``Arg) qPure) (← as.mapM qArg)

def qLit : LitValue → MetaM Expr
  | .nat n => pure (mkApp (mkConst ``LitValue.nat) (toExpr n))
  | .str s => pure (mkApp (mkConst ``LitValue.str) (toExpr s))
  | _ => throwError "cannot quote a fixed-width literal"

def qLetValue : LetValue .pure → MetaM Expr
  | .lit l => return mkApp2 (mkConst ``LetValue.lit) qPure (← qLit l)
  | .erased => pure (mkApp (mkConst ``LetValue.erased) qPure)
  | .proj tn i x _ => pure (mkApp5 (mkConst ``LetValue.proj) qPure (toExpr tn) (toExpr i) (toExpr x) qPureRfl)
  | .const c us args _ => do
    let qus := qList (mkConst ``Level) (← us.mapM qLevel)
    return mkApp5 (mkConst ``LetValue.const) qPure (toExpr c) qus (← qArgs args) qPureRfl
  | .fvar x args => return mkApp3 (mkConst ``LetValue.fvar) qPure (toExpr x) (← qArgs args)

def qParam (p : Param .pure) : MetaM Expr :=
  return mkApp5 (mkConst ``Param.mk) qPure (toExpr p.fvarId) (toExpr p.binderName) (← qExpr p.type)
    (toExpr p.borrow)

def qParams (ps : Array (Param .pure)) : MetaM Expr :=
  return qArray (mkApp (mkConst ``Param) qPure) (← ps.mapM qParam)

mutual
partial def qCode : Code .pure → MetaM Expr
  | .let d k => do
    let qd := mkApp5 (mkConst ``LetDecl.mk) qPure (toExpr d.fvarId) (toExpr d.binderName)
      (← qExpr d.type) (← qLetValue d.value)
    return mkApp3 (mkConst ``Code.let) qPure qd (← qCode k)
  | .fun d k _ => return mkApp4 (mkConst ``Code.fun) qPure (← qFunDecl d) (← qCode k) qPureRfl
  | .jp d k => return mkApp3 (mkConst ``Code.jp) qPure (← qFunDecl d) (← qCode k)
  | .jmp x args => return mkApp3 (mkConst ``Code.jmp) qPure (toExpr x) (← qArgs args)
  | .cases c => do
    let alts ← c.alts.mapM qAlt
    let qc := mkApp5 (mkConst ``Cases.mk) qPure (toExpr c.typeName) (← qExpr c.resultType)
      (toExpr c.discr) (qArray (mkApp (mkConst ``Alt) qPure) alts)
    return mkApp2 (mkConst ``Code.cases) qPure qc
  | .return x => pure (mkApp2 (mkConst ``Code.return) qPure (toExpr x))
  | .unreach t => return mkApp2 (mkConst ``Code.unreach) qPure (← qExpr t)
  | _ => throwError "cannot quote impure code"
partial def qFunDecl : FunDecl .pure → MetaM Expr
  | .mk x n ps t v => do
    let qps ← qParams ps
    return mkApp6 (mkConst ``FunDecl.mk) qPure (toExpr x) (toExpr n) qps (← qExpr t) (← qCode v)
partial def qAlt : Alt .pure → MetaM Expr
  | .alt c ps code _ => do
    let qps ← qParams ps
    return mkApp5 (mkConst ``Alt.alt) qPure (toExpr c) qps (← qCode code) qPureRfl
  | .default code => return mkApp2 (mkConst ``Alt.default) qPure (← qCode code)
  | _ => throwError "cannot quote impure code"
end

def qInline : Compiler.InlineAttributeKind → Expr
  | .inline => mkConst ``Compiler.InlineAttributeKind.inline
  | .noinline => mkConst ``Compiler.InlineAttributeKind.noinline
  | .macroInline => mkConst ``Compiler.InlineAttributeKind.macroInline
  | .inlineIfReduce => mkConst ``Compiler.InlineAttributeKind.inlineIfReduce
  | .alwaysInline => mkConst ``Compiler.InlineAttributeKind.alwaysInline

def qOption (ty : Expr) : Option Expr → Expr
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e
  | none => mkApp (mkConst ``Option.none [0]) ty

def qDecl (d : Decl .pure) : MetaM Expr := do
  let .code c := d.value | throwError "cannot quote an extern declaration"
  let sig := mkApp6 (mkConst ``Signature.mk) qPure (toExpr d.name) (toExpr d.levelParams)
    (← qExpr d.type) (← qParams d.params) (toExpr d.safe)
  return mkApp5 (mkConst ``Decl.mk) qPure sig (mkApp2 (mkConst ``DeclValue.code) qPure (← qCode c))
    (toExpr d.recursive)
    (qOption (mkConst ``Compiler.InlineAttributeKind) (d.inlineAttr?.map qInline))

def compTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name)
  (mkApp (mkConst ``Option [0]) (mkApp (mkConst ``Decl) qPure))

def qComps (comps : List Component) : MetaM Expr := do
  let qc ← comps.mapM fun comp => do
    let es ← comp.mapM fun (n, d?) => do
      let qd ← match d? with
        | some d => pure (some (← qDecl d))
        | none => pure none
      return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Name)
        (mkApp (mkConst ``Option [0]) (mkApp (mkConst ``Decl) qPure)) (toExpr n)
        (qOption (mkApp (mkConst ``Decl) qPure) qd)
    return qList compTy es
  return qList (mkApp (mkConst ``List [0]) compTy) qc

def qCVal (v : ConstantVal) : MetaM Expr :=
  return mkApp3 (mkConst ``ConstantVal.mk) (toExpr v.name) (toExpr v.levelParams) (← qExpr v.type)

def qConstInfo : ConstantInfo → MetaM Expr
  | .inductInfo iv => do
    let v := mkAppN (mkConst ``InductiveVal.mk) #[← qCVal iv.toConstantVal, toExpr iv.numParams,
      toExpr iv.numIndices, toExpr iv.all, toExpr iv.ctors, toExpr iv.numNested, toExpr iv.isRec,
      toExpr iv.isUnsafe, toExpr iv.isReflexive]
    return mkApp (mkConst ``ConstantInfo.inductInfo) v
  | .ctorInfo ci => do
    let v := mkAppN (mkConst ``ConstructorVal.mk) #[← qCVal ci.toConstantVal, toExpr ci.induct,
      toExpr ci.cidx, toExpr ci.numParams, toExpr ci.numFields, toExpr ci.isUnsafe]
    return mkApp (mkConst ``ConstantInfo.ctorInfo) v
  | ci => throwError "cannot quote the declaration {ci.name}"

partial def qVal : Val → MetaM Expr
  | .erased => pure (mkConst ``Val.erased)
  | .nat n => pure (mkApp (mkConst ``Val.nat) (toExpr n))
  | .str s => pure (mkApp (mkConst ``Val.str) (toExpr s))
  | .ctor c args => do
    let qas := qList (mkConst ``Val) (← args.mapM qVal)
    return mkApp2 (mkConst ``Val.ctor) (toExpr c) qas
  | _ => throwError "cannot quote a closure"

/-! ## `#erase_lcnf_certify` -/

def addDef (n : Name) (ty val : Expr) : MetaM Unit := do
  addDecl <| .defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe [n])

/-- Add a theorem, checked by the kernel before the command continues (an error if the kernel
rejects it, e.g. because its evaluation is stuck). -/
def addThm (n : Name) (ty val : Expr) : MetaM Unit := do
  let decl := Declaration.thmDecl { name := n, levelParams := [], type := ty, value := val, all := [n] }
  match (← getEnv).addDeclCore 0 100000 decl none with
  | .ok env => setEnv env
  | .error e => throwError "#erase_lcnf_certify: the kernel rejects {n}: {e.toMessageData (← getOptions)}"

/-! ## The kernel value -/

register_option erase_lcnf.certify.native : Bool := {
  defValue := false
  descr := "#erase_lcnf_certify: when `rfl` and `decide` fail, prove `f.kernel_value_native` by \
    `native_decide`. Off by default: `native_decide` evaluates `f` with the compiled code, the code \
    the certificate is about, so it can prove an equation that the kernel refutes (an \
    `@[implemented_by]` whose implementation differs from the definition)."
}

register_option erase_lcnf.certify.timing : Bool := {
  defValue := false
  descr := "#erase_lcnf_certify: print the time taken to prove `f.kernel_value`"
}

/-- The kernel term of a first-order LCNF value `v` at the type `T`: a raw literal for a `Nat`,
the constructor applied to the parameters of `T` and to the kernel terms of its fields. An erased
value, a string, a closure, or a constructor whose type is not an application of its inductive is
rejected. -/
partial def kernelTerm (T : Expr) (v : Val) : MetaM Expr := do
  let T ← whnf T
  match v with
  | .nat n =>
    unless T.isConstOf ``Nat do throwError "kernelTerm: the number {n} at the type {T}"
    return mkRawNatLit n
  | .ctor c args =>
    let .ctorInfo cv ← getConstInfo c | throwError "kernelTerm: {c} is not a constructor"
    let .const I us := T.getAppFn | throwError "kernelTerm: {c} at the type {T}"
    unless I == cv.induct do throwError "kernelTerm: {c} at the type {T}"
    unless args.length == cv.numParams + cv.numFields do
      throwError "kernelTerm: {c} with {args.length} arguments"
    let ps := T.getAppArgs.toList.take cv.numParams
    unless ps.length == cv.numParams do throwError "kernelTerm: {c} at the type {T}"
    let mut e := mkAppN (mkConst c us) ps.toArray
    for a in args.drop cv.numParams do
      let ety ← whnf (← inferType e)
      let .forallE _ dom _ _ := ety | throwError "kernelTerm: {c} is applied to too many fields"
      e := mkApp e (← kernelTerm dom a)
    return e
  | .erased => throwError "kernelTerm: an erased value (a type or a proof) at the type {T}"
  | _ => throwError "kernelTerm: a value that is not first order at the type {T}"

/-- How `f.kernel_value` was proved. -/
inductive KernelProof where
  | rfl | decide | native | failed (msg : String)

def KernelProof.toString : KernelProof → String
  | .rfl => "rfl" | .decide => "decide" | .native => "native_decide"
  | .failed m => s!"failed ({m})"

/-- Elaborate the tactic proof `tac` of `ty`, without error recovery. -/
def elabTacProof (tac : TSyntax `tactic) (ty : Expr) : TermElabM Expr := do
  let stx ← `(by $tac:tactic)
  Term.withoutErrToSorry do
    let prf ← Term.elabTermEnsuringType stx ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let prf ← instantiateMVars prf
    if prf.hasSorry || prf.hasMVar then throwError "the proof is incomplete"
    return prf

/-- Add `f.kernel_value : f = e` (by the kernel's `rfl`, else `decide`; else, only under
`set_option erase_lcnf.certify.native true`, `f.kernel_value_native` by `native_decide`),
`f.kernel_erase : readback F f.lcnf_value =
kernelErase F e []` (by `rfl`), and `f.compiled_correct`: the success of the translation implies
`f = e` and the statement of `f.lcnf_correct`. -/
def certifyKernel (f : Name) (v : Val) (F val : Expr) (nThm : Name) (thmTy : Expr) :
    TermElabM Unit := do
  let ci ← getConstInfo f
  let T := ci.type
  let e ← try kernelTerm T v
    catch ex =>
      logWarning m!"#erase_lcnf_certify: {f}: no kernel term: {ex.toMessageData}"
      return
  let lvl ← getLevel T
  let eqTy := mkApp3 (mkConst ``Eq [lvl]) T (mkConst f) e
  let t0 ← IO.monoMsNow
  let maxHb := maxHeartbeats.get (← getOptions) * 1000
  -- `rfl`: the kernel checks `Eq.refl e : f = e`
  let nKv := f ++ `kernel_value
  let rflDecl := Declaration.thmDecl
    { name := nKv, levelParams := [], type := eqTy, value := mkApp2 (mkConst ``Eq.refl [lvl]) T e,
      all := [nKv] }
  let mut how : KernelProof := .failed ""
  let mut nKvAdded := nKv
  match (← getEnv).addDeclCore maxHb.toUSize 100000 rflDecl none with
  | .ok env => setEnv env; how := .rfl
  | .error ex =>
    let rflMsg ← (ex.toMessageData (← getOptions)).toString
    let s ← saveState
    try
      let prf ← elabTacProof (← `(tactic| decide)) eqTy
      addThm nKv eqTy prf
      how := .decide
    catch ex2 =>
      s.restore
      let decMsg ← ex2.toMessageData.toString
      let nNat := f ++ `kernel_value_native
      if !erase_lcnf.certify.native.get (← getOptions) then
        how := .failed s!"rfl: {rflMsg.take 300}; decide: {decMsg.take 300}"
      else
        try
          let prf ← elabTacProof (← `(tactic| native_decide)) eqTy
          addDecl (.thmDecl { name := nNat, levelParams := [], type := eqTy, value := prf, all := [nNat] })
          how := .native
          nKvAdded := nNat
        catch ex3 =>
          s.restore
          let natMsg ← ex3.toMessageData.toString
          how := .failed s!"rfl: {rflMsg.take 200}; decide: {decMsg.take 200}; native_decide: {natMsg.take 200}"
  let t1 ← IO.monoMsNow
  let timing := if erase_lcnf.certify.timing.get (← getOptions) then s!" ({t1 - t0} ms)" else ""
  if let .failed m := how then
    logWarning m!"#erase_lcnf_certify: {f}: the kernel value {e} is not proved{timing}; \
      neither {nKv} nor {f ++ `compiled_correct} is added: {m}"
    return
  logInfo m!"{nKvAdded} : {eqTy} by {how.toString}{timing}"
  -- the erasure of the kernel term is the readback
  let qe ← qExpr e
  let lbTy := mkConst ``LBTerm
  let rb := mkApp2 (mkConst ``readback) F val
  let ke := mkApp3 (mkConst ``kernelErase) F qe (mkApp (mkConst ``List.nil [0]) lbTy)
  let nKe := f ++ `kernel_erase
  addThm nKe (mkApp3 (mkConst ``Eq [1]) lbTy rb ke) (mkApp2 (mkConst ``Eq.refl [1]) lbTy rb)
  -- the conjunction
  let .forallE hn H B bi := thmTy | throwError "#erase_lcnf_certify: unexpected statement"
  let ccTy := Expr.forallE hn H (mkApp2 (mkConst ``And) eqTy B) bi
  let ccPrf := Expr.lam hn H (mkApp4 (mkConst ``And.intro) eqTy B (mkConst nKvAdded)
    (mkApp (mkConst nThm) (.bvar 0))) bi
  let nCc := f ++ `compiled_correct
  addThm nCc ccTy ccPrf
  logInfo m!"{nCc} : {ccTy}"

elab "#erase_lcnf_certify " id:ident : command => liftTermElabM do
  let f ← targetOf id
  let o ← runChecks f
  unless o.failures.isEmpty do
    throwError "#erase_lcnf_certify: {f}: failing hypotheses: {String.intercalate "; " o.failures.toList}"
  let some v := o.value | throwError "#erase_lcnf_certify: no value"
  -- the data
  let decls ← o.pc.decls.mapM fun ci => qConstInfo ci
  let nDecls := f ++ `lcnf_decls
  addDef nDecls (mkApp (mkConst ``List [0]) (mkConst ``ConstantInfo))
    (qList (mkConst ``ConstantInfo) decls)
  let nComps := f ++ `lcnf_comps
  addDef nComps (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) compTy)) (← qComps o.comps)
  let nExt := f ++ `lcnf_externs
  addDef nExt (mkApp (mkConst ``List [0]) (mkConst ``Name)) (toExpr o.externs)
  let nPc := f ++ `lcnf_pc
  addDef nPc (mkConst ``PureCtx) (mkApp2 (mkConst ``PureCtx.mk) (mkConst nDecls)
    (mkApp2 (mkConst ``viewOf) (mkConst nDecls) (mkConst nExt)))
  let nVal := f ++ `lcnf_value
  addDef nVal (mkConst ``Val) (← qVal v)
  -- the checks, by the kernel's evaluation
  let pc := mkConst nPc
  let comps := mkConst nComps
  let fe := toExpr f
  let fuel := toExpr checkedFuel
  let val := mkConst nVal
  let tru := mkConst ``Bool.true
  let eqB (lhs : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs tru
  let reflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tru
  let nChk := f ++ `lcnf_check
  addThm nChk (eqB (mkApp4 (mkConst ``checkAll) pc comps fe (mkConst ``Bool.false))) reflB
  let nFo := f ++ `lcnf_fo
  addThm nFo (eqB (mkApp (mkConst ``firstOrderB) val)) reflB
  let F := mkApp (mkConst ``findConst) (mkApp (mkConst ``PureCtx.decls) pc)
  let P := mkApp2 (mkConst ``progOfComps) F comps
  let resTy := mkApp (mkConst ``LcnfProof.Res) (mkConst ``Val)
  let okV := mkApp2 (mkConst ``LcnfProof.Res.ok) (mkConst ``Val) val
  let nTyped := f ++ `lcnf_typed
  addThm nTyped (mkApp3 (mkConst ``Eq [1]) resTy (mkApp4 (mkConst ``Sim.evalDeclT) F P fuel fe) okV)
    (mkApp2 (mkConst ``Eq.refl [1]) resTy okV)
  -- the theorem
  let prf := mkAppN (mkConst ``checked_correct) #[pc, comps, fe, fuel, val, mkConst nChk,
    mkConst nTyped, mkConst nFo]
  let ty ← inferType prf
  let nThm := f ++ `lcnf_correct
  addThm nThm ty prf
  logInfo m!"{nThm} : {ty}"
  -- the kernel value
  certifyKernel f v F val nThm ty
