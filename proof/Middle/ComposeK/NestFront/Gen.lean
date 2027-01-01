import Middle.ComposeK.NestFront.Eta

/-!
# The generator of the program without nested types

`generate e` declares in Lean's environment, for a closed term `e` over nested inductive types, a program that computes the same over a mutual
block, and returns the new term with the tables of what corresponds to what.

* **Blocks.** A nested inductive block, or an inductive type that mentions one, gets a copy `T._n`. Each container at a nested occurrence
  (`List Rose`, `Option Two`, a container of the user) is a further type of the block, `T._n._c0`, …: the auxiliary types of Lean's kernel, read
  from the type of the recursor. No container is named here.
* **Functions.** A function that mentions such a type, or that is applied to one, gets a copy for its type arguments. The copy keeps its type
  parameters, and does not use them: `len : (α : Type) → List α → Nat` at `Rose` becomes `(α : Type) → Rose._n._c0 → Nat`, and a call `len α t`
  becomes `len' α t`. So the two programs have the same λs and the same applications, and differ in the names of constants, and in what stands in
  front of the fields of a constructor and of the major premise of `casesOn`.
* **Recursion.** Lean's elaborator makes the values of the copies by structural recursion over the new block. The compiled body
  (`Erasure.preDef?`) is the translation of the old one.

**Nothing here is trusted.** Lean's kernel checks each new declaration when it is added; the theorem uses the result only through the checks of the
typed environment, of `nestB` and of `corrB`.

* **Well-founded recursion.** The copy has the compiled body and, for the kernel, a fixed number of unfoldings of it (`unfoldings`).
* **Parameters that are values**, as `sig` in `Term sig` with `List (Term sig)`. A copy keeps the variable in its terms; in its types stands the
  closed value, in the form of `canonical`.

**Refused**, with a message: a recursor of a nested block, a type argument that depends on a value of the run, a function with a type
argument that is missing, and an inductive type of the user with a field `List α` at `α := Rose` that is not itself in the nested block.
-/

open Lean Meta Elab Erasure

namespace Middle.NestFront

/-- An inductive block and its copy. -/
structure Block where
  /-- The level parameters, and the number of parameters. -/
  lps : List Name
  nparams : Nat
  /-- The types of the block, and their copies. -/
  old : List Name
  new : List Name
  /-- The containers at the nested occurrences, as functions of the parameters of the block, and the types that replace them. -/
  keys : Array Expr
  auxs : Array Name
  deriving Inhabited

/-- What a copy of a function is made for: the function, its levels and its type arguments. -/
structure Key where
  const : Name
  us : List Level
  args : Array (Option Expr)
  deriving BEq, Inhabited

/-- A group of recursive functions that is being copied. -/
structure Group where
  /-- The functions of the block, in its order. -/
  all : List Name
  /-- What is still to be copied. -/
  queue : List (Key × Name) := []
  deriving Inhabited

structure GenState where
  blocks : Array Block := #[]
  clones : Array (Key × Name) := #[]
  groups : List Group := []
  /-- The copies of the auxiliary functions of `match`. -/
  matchers : NameSet := {}
  /-- The compiled bodies of the copies of recursive functions, under the name `f._unsafe_rec`. -/
  bodies : NameMap DefinitionVal := {}
  /-- Whether a constant reaches a nested inductive type. -/
  reaches : NameMap Bool := {}
  /-- The compiled bodies of the functions of the old program, as far as asked for. -/
  rules : NameMap (Option DefinitionVal) := {}
  next : Nat := 0
  /-- A theorem is being translated. Nothing in it is compared with the source. -/
  inProof : Bool := false

/-- The type variables of a copy, with their closed values. -/
abbrev GenM := ReaderT (Array (Expr × Expr)) (StateT GenState MetaM)

/-- `e` with the values of the type variables. -/
def inst (e : Expr) : GenM Expr := do
  let tvs ← read
  if tvs.isEmpty then return e
  Core.betaReduce (e.replaceFVars (tvs.map (·.1)) (tvs.map (·.2)))

/-- The compiled body of a function of the old program. -/
def ruleOf (c : Name) : GenM (Option DefinitionVal) := do
  if let some r := (← get).rules.find? c then return r
  let r := match ← FrontProg.EqDef.ruleBody c with
    | .body u => some u
    | _ => none
  modify fun s => { s with rules := s.rules.insert c r }
  return r

/-- Whether the value `v` of a definition uses its argument number `i`. -/
def usesArg (v : Expr) (i : Nat) : Bool :=
  match i, v with
  | 0, .lam _ _ b _ => b.hasLooseBVar 0
  | i + 1, .lam _ _ b _ => usesArg b i
  | _, .mdata _ v => usesArg v i
  | _, _ => true

/-- `e` with each definition unfolded that ignores one of its arguments, for the search of constants (the levels are not instantiated): the tactic of a
field `autoParam T tac` is a value of a nested inductive type of Lean, and is no part of the program. -/
partial def dropIgnored (env : Environment) (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .app .. => match e.getAppFn with
      | .const c _ => match env.find? c with
        | some (.defnInfo d) =>
          let args := e.getAppArgs
          if (List.range args.size).all fun i => usesArg d.value i then none
          else some (dropIgnored env (d.value.beta args))
        | _ => none
      | _ => none
    | _ => none

/-- The constant reaches a nested inductive type, through types and through the values of definitions. -/
partial def reachesNested (c : Name) : GenM Bool := do
  if let some b := (← get).reaches.find? c then return b
  modify fun s => { s with reaches := s.reaches.insert c false }
  let env ← getEnv
  let some ci := env.find? c | return false
  let consts (e : Expr) : List Name := (dropIgnored env e).getUsedConstants.toList
  let below : List Name := match ci with
    | .inductInfo iv => consts ci.type ++ iv.ctors ++ iv.all
    | .ctorInfo cv => consts ci.type ++ [cv.induct]
    | .recInfo r => consts ci.type ++ r.all
    | .defnInfo d => consts ci.type ++ consts d.value
    | _ => consts ci.type
  let own := match ci with
    | .inductInfo iv => iv.numNested != 0
    | _ => false
  let mut r := own
  for d in below do
    if r then break
    if d != c then r ← reachesNested d
  modify fun s => { s with reaches := s.reaches.insert c r }
  return r

/-- The copy of an inductive type outside its containers. -/
def newType (T : Name) : GenM Name := do
  for b in (← get).blocks do
    if let some i := b.old.idxOf? T then return b.new.getD i T
  return T

/-- The type is of the shape `Π xs, Sort u` with `u ≠ 0`. A proposition or a predicate is no reason for a copy: the function is used at the
translated one. -/
def isFormer (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ t => do
    match ← whnf t with
    | .sort u => return !(← instantiateLevelMVars u).isAlwaysZero
    | _ => return false

/-- For the first `n` arguments of a function, whether each is a type or a function to types. -/
def formerArgs (fty : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let mut ty := fty
  let mut r := #[]
  for a in args do
    unless ty.isForall do ty ← whnf ty
    match ty with
    | .forallE _ d b _ =>
      r := r.push (← isFormer d)
      ty := b.instantiate1 a
    | _ => r := r.push false
  return r

/-- The replacement of a container at a nested occurrence: the new type, its levels and the parameters of the block. `e` is the container at its
parameters. -/
def matchKey (e : Expr) : GenM (Option (Name × List Level × Array Expr)) := do
  let .const J _ := e.getAppFn | return none
  for b in (← get).blocks do
    for (key, aux) in b.keys.zip b.auxs do
      let r ← withNewMCtxDepth do
        let us ← b.lps.mapM fun _ => mkFreshLevelMVar
        let (ms, _, body) ← lambdaMetaTelescope (key.instantiateLevelParams b.lps us) b.nparams
        unless body.getAppFn.isConstOf J do return none
        unless ← withReducible (isDefEq body e) do return none
        let ps ← ms.mapM instantiateMVars
        let us ← us.mapM instantiateLevelMVars
        if ps.any (·.hasExprMVar) || us.any (·.hasMVar) then return none
        return some (aux, us, ps)
      if r.isSome then return r
  return none

/-- The inductive types at their parameters that occur in a term. -/
def containersIn (env : Environment) (t : Expr) : Array Expr :=
  go #[] t
where
  go (r : Array Expr) (e : Expr) : Array Expr :=
    let r := match e.getAppFn with
      | .const J _ => match env.find? J with
        | some (.inductInfo iv) =>
          let k := mkAppN e.getAppFn (e.getAppArgs.extract 0 iv.numParams)
          if e.getAppNumArgs ≥ iv.numParams && !k.hasLooseBVars then r.push k else r
        | _ => r
      | _ => r
    match e with
    | .app f a => go (go r f) a
    | .lam _ d b _ | .forallE _ d b _ => go (go r d) b
    | .letE _ d v b _ => go (go (go r d) v) b
    | .mdata _ e | .proj _ _ e => go r e
    | _ => r

/-- Whether the type `t` of a constant itself has a container that is replaced, at the arguments `args`. A container inside an argument does not
count: it is translated with the argument. -/
def replacedIn (t : Expr) (args : Array Expr) : GenM Bool := do
  let heads ← forallBoundedTelescope t args.size fun qs t => forallTelescope t fun xs b => do
    let mut heads : Array Expr := #[]
    for t in (← (qs ++ xs).mapM fun x => inferType x).push b do
      heads := heads ++ containersIn (← getEnv) t
    return (heads.map (·.replaceFVars qs args)).filter (!·.hasFVar)
  heads.anyM fun e => return (← matchKey (← Core.betaReduce e)).isSome

/-- **A predicate that has no translation**: an inductive proposition, not over the nested type itself, whose own declaration at these parameters
speaks of a container that is replaced, as `List.Mem` at `Rose`. The translated program has `True` in its place: the relation of the two programs
compares types only as types, and the kernel accepts the translated program or not. -/
def losesSense (iv : InductiveVal) (us : List Level) (args : Array Expr) : GenM Bool := do
  if args.size < iv.numParams || (← reachesNested iv.name) then return false
  let ps := args.extract 0 iv.numParams
  let mut any := false
  for p in ps do
    for c in p.getUsedConstants do any := any || (← reachesNested c)
  unless any do return false
  unless ← forallTelescopeReducing iv.type fun _ t => return t.isProp do return false
  (iv.name :: iv.ctors).anyM fun c => do
    replacedIn ((← getConstInfo c).type.instantiateLevelParams iv.levelParams us) ps

/-- An element of a type, for the value of a function after its unfoldings. -/
partial def someElement (T : Expr) (depth : Nat := 4) : MetaM (Option Expr) := do
  match depth with
  | 0 => return none
  | depth + 1 =>
    forallTelescopeReducing T fun xs R => do
      let wrap (e : Expr) : MetaM (Option Expr) := some <$> mkLambdaFVars xs e
      if R.isSort then return ← wrap (← if R.isProp then pure (mkConst ``True) else pure (.const ``PUnit [R.sortLevel!]))
      let .const I us := R.getAppFn | return ← fromVars xs R
      let some (.inductInfo iv) := (← getEnv).find? I | return ← fromVars xs R
      if ← Meta.isProp R then return ← if iv.name == ``True then wrap (mkConst ``True.intro) else fromVars xs R
      for c in iv.ctors do
        let mut e := mkAppN (.const c us) (R.getAppArgs.extract 0 iv.numParams)
        let mut t ← whnf (← inferType e)
        let mut good := true
        while good && t.isForall do
          match ← someElement t.bindingDomain! depth with
          | some a =>
            e := .app e a
            t ← whnf (t.bindingBody!.instantiate1 a)
          | none => good := false
        if good then
          if ← withNewMCtxDepth (isDefEq t R) then return ← wrap e
      fromVars xs R
where
  fromVars (xs : Array Expr) (R : Expr) : MetaM (Option Expr) := do
    for x in xs do
      if ← withNewMCtxDepth (isDefEq (← inferType x) R) then return some (← mkLambdaFVars xs x)
    try return some (← mkLambdaFVars xs (← mkDefault R)) catch _ => return none

/-- The number of unfoldings that the copy of a function by well-founded recursion has. -/
def unfoldings : Nat := 100

/-- **The values of the copies of a group of functions by well-founded recursion**: `unfoldings` unfoldings of the bodies over some element of the
type. They need no proof that the recursion ends. `defs` has the names, types and bodies. -/
def unfoldedValues (defs : Array (Name × Expr × Expr)) : MetaM (Array Expr) := do
  let types := defs.toList.map fun (_, t, _) => t
  let P ← pack types
  let bases ← defs.toList.mapM fun (n, t, _) => do
    let some e ← someElement t | throwError "no element of the result type of `{n}` was found"
    return e
  let base ← tuple bases
  let news := defs.map (·.1)
  let step ← withLocalDeclD `n (mkConst ``Nat) fun k => withLocalDeclD `ih P fun ih => do
    let bodies ← defs.toList.mapM fun (_, _, v) => do
      let ps ← news.toList.zipIdx.mapM fun (_, i) => proj ih i news.size
      return (v.replace fun
        | .const c _ => (news.idxOf? c).map fun i => ps[i]!
        | _ => none).headBeta
    mkLambdaFVars #[k, ih] (← Core.betaReduce (← tuple bodies))
  let r := mkApp4 (.const ``Nat.rec [← getLevel P]) (.lam `x (mkConst ``Nat) P .default) base step (.lit (.natVal unfoldings))
  (List.range news.size).toArray.mapM fun i => proj r i news.size
where
  pack : List Expr → MetaM Expr
    | [] => return mkConst ``Nat
    | [t] => return t
    | t :: ts => do mkAppM ``PProd #[t, ← pack ts]
  tuple : List Expr → MetaM Expr
    | [] => return mkConst ``Nat.zero
    | [t] => return t
    | t :: ts => do mkAppM ``PProd.mk #[t, ← tuple ts]
  proj (e : Expr) : Nat → Nat → MetaM Expr
    | 0, 1 => return e
    | 0, _ => mkAppM ``PProd.fst #[e]
    | i + 1, n => do proj (← mkAppM ``PProd.snd #[e]) i (n - 1)

/-- A new proof of a translated statement, if a tactic finds one. The predicates that lost their sense (`losesSense`) are `True` in it. The proof of the
source is translated only if this fails: a proof by `noConfusion` speaks of a type that varies. -/
def proveNew (type : Expr) : MetaM (Option Expr) := do
  let isTrue (e : Expr) : MetaM Bool := do
    if e.hasLooseBVars || !(e.isApp || e.isConst) then return false
    try
      unless ← Meta.isProp e do return false
      return (← whnf e).isConstOf ``True
    catch _ => return false
  let type ← Meta.transform type (pre := fun e => do if ← isTrue e then return .done (mkConst ``True) else return .continue)
  let direct ← forallTelescopeReducing type fun xs b => do
    if b.isConstOf ``True then some <$> mkLambdaFVars xs (mkConst ``True.intro) else return none
  if direct.isSome then return direct
  let s ← saveState
  try
    let m ← mkFreshExprMVar type
    let (gs, _) ← Elab.runTactic m.mvarId! (← `(tactic| (intros; first | assumption | (simp_all; done) | (constructor <;> intros <;> simp_all; done) | grind)))
    let v ← instantiateMVars m
    if gs.isEmpty && !v.hasMVar && !v.hasSorry then return some v
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- A closed value as constructors at values, as far as its evaluation goes: it is equal to `e` for the kernel. A parameter of a type that is a value
stands in the constructors of a container in this form, since the program with nested types has nothing in its place that is evaluated. -/
partial def canonical (e : Expr) : MetaM Expr := do
  let t ← inferType e
  if ← isFormer t then
    let .const c _ := e.getAppFn | return e
    unless (← getEnv).find? c matches some (.inductInfo _) do return e
    return mkAppN e.getAppFn (← e.getAppArgs.mapM canonical)
  if ← isProp t then
    -- a proof becomes a constant, which is not evaluated
    if e.isConst || e.hasLevelParam then return e
    return .const (← mkAuxLemma [] t e) []
  if let some n ← getNatValue? e then return .lit (.natVal n)
  let v ← whnf e
  match v with
  | .lit _ | .lam .. => return v
  | _ =>
    let .const c _ := v.getAppFn | return e
    let some (.ctorInfo cv) := (← getEnv).find? c | return e
    if cv.induct == ``Nat then
      -- the literal of a number that is given by its constructors
      let some n ← evalNat v |>.run | return e
      return .lit (.natVal n)
    return mkAppN v.getAppFn (← v.getAppArgs.mapM canonical)

/-- For the first arguments of a function, whether each is a value that is a parameter of a nested type in the type of the function, as `sig` in
`size : (sig : Signature) → Term sig → Nat`. -/
def valueArgs (fty : Expr) (n : Nat) : GenM (Array Bool) :=
  forallBoundedTelescope fty n fun xs b => forallTelescope b fun ys r => do
    let mut used : FVarIdSet := {}
    for t in (← (xs ++ ys).mapM fun x => inferType x).push r do
      for k in containersIn (← getEnv) t do
        if k.isApp && (← reachesNested k.getAppFn.constName!) then used := (collectFVars {} k).fvarSet.union used
    let used' := used
    (Array.range n).mapM fun i => match xs[i]? with
      | some x => do return used'.contains x.fvarId! && !(← isFormer (← inferType x))
      | none => return false

/-- The type variables of a copy stay in the arguments that it does not use; only the names of the types of the program change. -/
def literal (e : Expr) : GenM Expr := do
  for c in e.getUsedConstants do
    if ← reachesNested c then
      unless (← getEnv).find? c matches some (.inductInfo _) do
        throwError "a type argument mentions `{c}`, which is no inductive type:{indentExpr e}"
  let bs := (← get).blocks
  return e.replace fun
    | .const c us => bs.findSome? fun b => (b.old.idxOf? c).map fun i => .const (b.new.getD i c) us
    | _ => none

/-- The parts of an application of `T.casesOn`: levels before those of `T`, parameters, motive, indices, major premise, alternatives, the rest. -/
structure CasesParts where
  ind : InductiveVal
  elim : List Level
  us : List Level
  params : Array Expr
  motive : Expr
  indices : Array Expr
  major : Expr
  rest : Array Expr

def casesParts? (env : Environment) (c : Name) (us : List Level) (args : Array Expr) : Option CasesParts := do
  let .str T "casesOn" := c | none
  let some (.inductInfo iv) := env.find? T | none
  let (p, k) := (iv.numParams, iv.numIndices)
  guard (p + 1 + k + 1 ≤ args.size && us.length ≥ iv.levelParams.length)
  let n := us.length - iv.levelParams.length
  return { ind := iv, elim := us.take n, us := us.drop n, params := args.extract 0 p, motive := args[p]!, indices := args.extract (p + 1) (p + 1 + k)
           major := args[p + 1 + k]!, rest := args.extract (p + 1 + k + 1) args.size }

mutual

/-- **A type**, at the values of the type variables: each container at a nested occurrence is replaced. A definition that computes a type over
nested types is unfolded. -/
partial def trT (e₀ : Expr) : GenM Expr := do
  let e ← inst e₀
  for c in e.getUsedConstants do ensureBlock c
  go e
where
  go (e : Expr) : GenM Expr := do
    match e with
    | .forallE n d b bi =>
      let d' ← go d
      withLocalDecl n bi d fun x => return .forallE n d' ((← go (b.instantiate1 x)).abstract #[x]) bi
    | .lam n d b bi =>
      let d' ← go d
      withLocalDecl n bi d fun x => return .lam n d' ((← go (b.instantiate1 x)).abstract #[x]) bi
    | .letE _ _ v b _ => go (b.instantiate1 v)
    | .mdata _ e => go e
    | .const .. | .app .. =>
      let args := e.getAppArgs
      match e.getAppFn with
      | .const c us => match (← getEnv).find? c with
        | some (.inductInfo iv) =>
          if ← losesSense iv us args then
            unless args.size == iv.numParams + iv.numIndices do throwError "the predicate `{c}` at a nested type, without all its arguments"
            return .const ``True []
          let (f, args) ← indHead iv us args
          unless ← reachesNested iv.name <||> pure (f.constName! != iv.name) do return mkAppN f (← args.mapM go)
          return mkAppN f (← args.mapM fun a => do
            if a.hasFVar || a.hasLooseBVars || (← isFormer (← inferType a)) then go a else go (← canonical a))
        | some (.defnInfo d) =>
          if (← reachesNested c) && (← isFormer d.type) then
            for c in d.value.getUsedConstants do ensureBlock c
            go ((d.value.instantiateLevelParams d.levelParams us).beta args)
          else tr e
        | _ => tr e
      | f => return mkAppN (← go f) (← args.mapM go)
    | .proj .. => tr e
    | e => return e

/-- The head of a type `I args`, with the arguments that it has after it, not yet translated. -/
partial def indHead (iv : InductiveVal) (us : List Level) (args : Array Expr) : GenM (Expr × Array Expr) := do
  let e := mkAppN (.const iv.name us) (args.extract 0 iv.numParams)
  match ← matchKey e with
  | some (aux, vs, ps) => return (.const aux vs, ps ++ args.extract iv.numParams args.size)
  | none => return (.const (← newType iv.name) us, args)

/-- **A term.** The local context has the types of the old program. -/
partial def tr (e : Expr) : GenM Expr := do
  match e with
  | .lam n d b bi =>
    let d' ← trT d
    withLocalDecl n bi (← inst d) fun x => return .lam n d' ((← tr (b.instantiate1 x)).abstract #[x]) bi
  | .letE n d v b nd =>
    let d' ← trT d
    let v' ← tr v
    withLetDecl n (← inst d) (← inst v) fun x => return .letE n d' v' ((← tr (b.instantiate1 x)).abstract #[x]) nd
  | .forallE .. => trT e
  | .mdata m e => return .mdata m (← tr e)
  | .proj S i s =>
    let ty ← whnf (← inferType (← inst s))
    let S' ← match ty.getAppFn with
      | .const _ us => match (← getEnv).find? S with
        | some (.inductInfo iv) => do
          for c in ty.getUsedConstants do ensureBlock c
          pure ((← indHead iv us ty.getAppArgs).1.constName!)
        | _ => pure S
      | _ => pure S
    return .proj S' i (← tr s)
  | .const .. | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c us => trConst c us args
    | f =>
      let former ← formerArgs (← inferType (← inst f)) (← args.mapM (inst ·))
      let args' ← (args.zip former).mapM fun (a, b) => if b then literalArg a else tr a
      return mkAppN (← tr f) args'
  | e => return e

/-- `literal`, once the types that it mentions have their copies. -/
partial def lit (e : Expr) : GenM Expr := do
  for c in e.getUsedConstants do ensureBlock c
  literal e

/-- A type argument of a function that is no constant: it has to be the same in both programs. -/
partial def literalArg (a : Expr) : GenM Expr := do
  let l ← lit a
  let t ← trT a
  if (← get).inProof then return t
  unless l == t || (← isDefEq l t) do throwError "a local function is applied to a type over a nested type:{indentExpr a}"
  return l

/-- An application of a constant. -/
partial def trConst (c : Name) (us : List Level) (args : Array Expr) : GenM Expr := do
  let some ci := (← getEnv).find? c | throwError "unknown constant `{c}`"
  match ci with
  | .inductInfo _ => trT (mkAppN (.const c us) args)
  | .ctorInfo cv =>
    if args.size < cv.numParams then throwError "`{c}` without its parameters"
    let some (.inductInfo iv) := (← getEnv).find? cv.induct | throwError "`{cv.induct}` is no inductive type"
    let ps ← (args.extract 0 cv.numParams).mapM (inst ·)
    for p in ps do for d in p.getUsedConstants do ensureBlock d
    ensureBlock iv.name
    if ← losesSense iv us ps then return mkConst ``True.intro
    let (f, ps) ← indHead iv us ps
    let c' := if f.constName! == iv.name then c else f.constName! ++ c.replacePrefix iv.name .anonymous
    -- the parameters of the source, if they are those of the block
    let old := if f.constName! == (← newType iv.name) then args.extract 0 cv.numParams else #[]
    let ps' ← ps.mapIdxM fun i p => do
      if ← isFormer (← inferType p) then trT p else match old[i]? with
        | some p₀ => if p₀ == p || p.hasFVar then tr p₀ else tr (← canonical p)
        | none => if p.hasFVar then tr p else tr (← canonical p)
    return mkAppN (.const c' f.constLevels!) (ps' ++ (← (args.extract cv.numParams args.size).mapM tr))
  | .recInfo r =>
    let n := r.numParams + r.numMotives
    let ps ← (args.extract 0 r.numParams).mapM (inst ·)
    for p in ps do for d in p.getUsedConstants do ensureBlock d
    if (← reachesNested c) || args.size < n then throwError "the recursor `{c}` of a nested type, or without its motives"
    for T in r.all do
      if (← matchKey (mkAppN (.const T (us.drop (us.length - ((← getConstInfo T).levelParams.length)))) ps)).isSome then
        throwError "the recursor `{c}` at a nested occurrence"
    let first := n + r.numMinors
    let args' ← args.zipIdx.mapM fun (a, i) => if i < n || (first ≤ i && i < first + r.numIndices) then trT a else tr a
    return mkAppN (.const c us) args'
  | .quotInfo q =>
    let n := match q.kind with
      | .type => 2 | .ctor => 2 | .lift => 3 | .ind => 3
    return mkAppN (.const c us) (← args.zipIdx.mapM fun (a, i) => if i < n then trT a else tr a)
  | _ =>
    if let some p := casesParts? (← getEnv) c us args then
      let ps ← p.params.mapM (inst ·)
      for q in ps do for d in q.getUsedConstants do ensureBlock d
      ensureBlock p.ind.name
      let (f, ps) ← indHead p.ind p.us ps
      return mkAppN (.const (.str f.constName! "casesOn") (p.elim ++ f.constLevels!))
        ((← ps.mapM trT) ++ #[← trT p.motive] ++ (← p.indices.mapM trT) ++ #[← tr p.major] ++ (← p.rest.mapM tr))
    if let some u ← ruleOf c then
      if args.size < Feat.Rec.WFCheck.lamCount u.value then return ← tr (etaCall u (.const c us) args)
    let args₁ ← args.mapM (inst ·)
    let former ← formerArgs (ci.type.instantiateLevelParams ci.levelParams us) args₁
    -- A type that depends on a value, as `{r // r ∈ l}`, is an argument like a value: no container at it is a type of a block.
    let former := (args₁.zip former).map fun (a, b) => b && !a.hasFVar
    -- A closed value that is a parameter of a nested type: the types of the copy have it in place of the variable, and the terms the variable.
    let vals ← valueArgs (ci.type.instantiateLevelParams ci.levelParams us) args.size
    let vals := (args₁.zip vals).map fun (a, b) => b && !a.hasFVar
    let mut lits : Array (Option Expr) := #[]
    let mut same := true
    for ((a, a₁), b) in (args.zip args₁).zip former do
      if b then
        let l ← lit a
        -- the type `List α` at `α := Rose` changes too, so an argument that mentions a type of a block is a reason for a copy
        same := same && (← lit a₁) == a₁ && (← trT a₁) == a₁
        lits := lits.push (some l)
      else lits := lits.push none
    -- a theorem whose statement has no container that is replaced holds at the new type
    if (ci matches .thmInfo _) && !same && !(← reachesNested c) then
      let plain ← pure (← get).inProof <||> (args.zip former).allM fun (a, b) => return !b || (← inst a) == a
      if ← pure plain <&&> notM (replacedIn (ci.type.instantiateLevelParams ci.levelParams us) args₁) then
        return mkAppN (.const c us) (← (args.zip former).mapM fun (a, b) => if b then trT a else tr a)
    let head ← if same && !(← reachesNested c) then pure (Expr.const c us) else do
      let kargs ← ((args₁.zip former).zip vals).mapM fun ((a, b), v) => do
        if b then return some a else if v then return some (← canonical a) else return none
      -- the last arguments say nothing if they are no types
      let kargs := kargs.toList.reverse.dropWhile (·.isNone) |>.reverse.toArray
      pure (.const (← clone { const := c, us, args := kargs }) [])
    let args' ← (args.zip lits).mapM fun (a, l) => match l with
      | some l => pure l
      | none => tr a
    return mkAppN head args'

/-- The copy of a function. Members of a group of recursive functions that is being copied wait in its queue. -/
partial def clone (k : Key) : GenM Name := do
  if let some (_, n) := (← get).clones.find? (·.1 == k) then return n
  let i := (← get).next
  if i > 5000 then throwError "too many copies of functions; the last is one of `{k.const}`"
  let n := k.const ++ Name.mkSimple s!"_n{i}"
  modify fun s => { s with next := i + 1, clones := s.clones.push (k, n) }
  let gs := (← get).groups
  if let some j := gs.findIdx? (·.all.contains k.const) then
    modify fun s => { s with groups := s.groups.modify j fun g => { g with queue := g.queue ++ [(k, n)] } }
    return n
  let ci ← getConstInfo k.const
  -- the new declarations are closed: the type variables of the caller are no part of them
  withReader (fun _ => #[]) do
    match ← FrontProg.EqDef.ruleBody k.const with
    | .body _ => cloneGroup k n
    | .noEquation w => throwError "`{k.const}`: {w}"
    | .notRecursive =>
      let p := (← get).inProof
      modify fun s => { s with inProof := (ci matches .thmInfo _) }
      try cloneOne k n catch ex => throwError "in the copy of `{k.const}`: {ex.toMessageData}"
      modify fun s => { s with inProof := p }
  return n

/-- A type or a value, at the type arguments of a key: the binder of each such argument stays, and the body uses the value. -/
partial def atKey (args : Array (Option Expr)) (isLam : Bool) (e : Expr) (i : Nat := 0) : GenM Expr := do
  if i ≥ args.size then return ← if isLam then tr e else trT e
  let bind (n : Name) (d b : Expr) (bi : BinderInfo) (mk : Expr → Expr → Expr) : GenM Expr := do
    let d₁ ← inst d
    match args[i]! with
    | some A =>
      let d' ← if ← isFormer d₁ then lit d else trT d
      withLocalDecl n bi d₁ fun x => do
        let b' ← withReader (·.push (x, A)) (atKey args isLam (b.instantiate1 x) (i + 1))
        return mk d' (b'.abstract #[x])
    | none =>
      let d' ← trT d
      withLocalDecl n bi d₁ fun x => return mk d' ((← atKey args isLam (b.instantiate1 x) (i + 1)).abstract #[x])
  match e, isLam with
  | .lam n d b bi, true => bind n d b bi fun d b => .lam n d b bi
  | .forallE n d b bi, false => bind n d b bi fun d b => .forallE n d b bi
  | .mdata _ e, _ => atKey args isLam e i
  | _, _ => throwError "a function with a type argument that its {if isLam then "value" else "type"} does not bind:{indentExpr e}"

/-- The copy of a function that is not recursive, or of a theorem. -/
partial def cloneOne (k : Key) (n : Name) : GenM Unit := do
  let ci ← getConstInfo k.const
  let type ← atKey k.args false (ci.type.instantiateLevelParams ci.levelParams k.us)
  match ci with
  | .defnInfo d =>
    let value ← atKey k.args true (d.value.instantiateLevelParams d.levelParams k.us)
    addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := d.hints, safety := .safe })
    setReducibilityStatus n (← getReducibilityStatus k.const)
    -- the preparation unfolds `ite` in the source, so it has to unfold a copy of it too (`LazyArgs.macroTable`)
    if Compiler.hasMacroInlineAttribute (← getEnv) k.const then
      if let .ok env := Compiler.setInlineAttribute (← getEnv) n .macroInline then setEnv env
    if (← getMatcherInfo? k.const).isSome then modify fun s => { s with matchers := s.matchers.insert n }
  | .thmInfo t =>
    let value ← match ← proveNew type with
      | some v => pure v
      | none => atKey k.args true (t.value.instantiateLevelParams t.levelParams k.us)
    addDecl (.thmDecl { name := n, levelParams := [], type, value })
  | _ => throwError "`{k.const}`, which has no definition, over a nested type"

/-- The copies of a group of recursive functions. -/
partial def cloneGroup (k : Key) (n : Name) : GenM Unit := do
  let env ← getEnv
  let .defnInfo d ← getConstInfo k.const | throwError "`{k.const}` is no definition"
  let structural := (Structural.eqnInfoExt.find? env k.const).isSome
  let all := FrontProg.EqDef.blockOf env d
  modify fun s => { s with groups := { all, queue := [(k, n)] } :: s.groups }
  let mut done : Array (Name × Name × Expr × Expr) := #[]
  repeat
    let g :: gs := (← get).groups | break
    let (k, n) :: q := g.queue | break
    modify fun s => { s with groups := { g with queue := q } :: gs }
    let ci ← getConstInfo k.const
    let .body u ← FrontProg.EqDef.ruleBody k.const | throwError "`{k.const}` has no equation"
    let type ← atKey k.args false (ci.type.instantiateLevelParams ci.levelParams k.us)
    let value ← atKey k.args true ((renameUnsafeRec u.value).instantiateLevelParams u.levelParams k.us)
    done := done.push (k.const, n, type, value)
  modify fun s => { s with groups := s.groups.tail }
  let mut defs : Array (Name × Expr × Expr) := #[]
  for f in all do
    match (done.filter (·.1 == f)).toList with
    | [(_, n, t, v)] => defs := defs.push (n, t, v)
    | [] => throwError "`{f}` is in the block of `{k.const}`, but no call reaches it"
    | _ => throwError "`{f}` calls itself at other types"
  let ms := (← get).matchers
  if structural then
    let preDefs ← defs.mapM fun (n, type, value) => do
      -- the elaborator changes the motive of a `match`, and a copy of its auxiliary function has none that it could change
      let value ← Meta.transform value (pre := fun e => do
        match e.getAppFn with
        | .const c _ => if ms.contains c then return .visit (← unfoldDefinition? e >>= fun e' => pure ((e'.getD e).headBeta)) else return .continue
        | _ => return .continue)
      return ({ ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := n, binders := .missing, type, value
                termination := .none } : PreDefinition)
    let act : TermElabM Unit := Structural.structuralRecursion ({}, {}) preDefs (preDefs.map fun _ => none)
    act.run'
  else
    for ((n, type, _), value) in defs.zip (← unfoldedValues defs) do
      addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .regular 0, safety := .safe })
  let news := defs.toList.map (·.1)
  for (n, type, value) in defs do
    let value := value.replace fun
      | .const c us => if news.contains c then some (.const (Compiler.mkUnsafeRecName c) us) else none
      | _ => none
    let u : DefinitionVal := { name := Compiler.mkUnsafeRecName n, levelParams := [], type, value, hints := .opaque, safety := .partial
                               all := news.map Compiler.mkUnsafeRecName }
    modify fun s => { s with bodies := s.bodies.insert u.name u }

/-- The copy of the block of an inductive type that reaches a nested one. -/
partial def ensureBlock (T : Name) : GenM Unit := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? T | return
  if (← get).blocks.any (·.old.contains T) || (← get).blocks.any (fun b => b.new.contains T || b.auxs.contains T) then return
  unless ← reachesNested T do return
  withReader (fun _ => #[]) do
    let new := iv.all.map (Name.str · "_n")
    let rec0 ← getConstInfoRec (mkRecName iv.all.head!)
    let keys ← if iv.numNested == 0 then pure #[] else
      forallBoundedTelescope rec0.type (rec0.numParams + rec0.numMotives) fun xs _ => do
        let ps := xs.extract 0 rec0.numParams
        (xs.extract (rec0.numParams + iv.all.length) xs.size).mapM fun m => do
          forallTelescope (← inferType m) fun is _ => do
            let ty ← inferType is.back!
            let .const J _ := ty.getAppFn | throwError "the recursor of `{T}` has an unexpected motive"
            let Jv ← getConstInfoInduct J
            mkLambdaFVars ps (mkAppN ty.getAppFn (ty.getAppArgs.extract 0 Jv.numParams))
    let auxs := keys.mapIdx fun i _ => new.head! ++ Name.mkSimple s!"_c{i}"
    modify fun s => { s with blocks := s.blocks.push { lps := iv.levelParams, nparams := iv.numParams, old := iv.all, new, keys, auxs } }
    let mut types : List InductiveType := []
    for (T, n) in iv.all.zip new do
      let v ← getConstInfoInduct T
      let ctors ← v.ctors.mapM fun c => do
        return ({ name := n ++ c.replacePrefix T .anonymous, type := ← trT (← getConstInfo c).type } : Constructor)
      types := types ++ [{ name := n, type := ← trT v.type, ctors }]
    for (key, n) in keys.zip auxs do
      let t ← lambdaBoundedTelescope key iv.numParams fun ps body => do
        let .const J vs := body.getAppFn | throwError "a container that is no inductive type"
        let Jv ← getConstInfoInduct J
        let at_ (c : Name) : GenM Expr := do
          let ci ← getConstInfo c
          mkForallFVars ps (← instantiateForall (ci.type.instantiateLevelParams ci.levelParams vs) body.getAppArgs)
        let ctors ← Jv.ctors.mapM fun c => do
          return ({ name := n ++ c.replacePrefix J .anonymous, type := ← trT (← at_ c) } : Constructor)
        return ({ name := n, type := ← trT (← at_ J), ctors } : InductiveType)
      types := types ++ [t]
    addDecl (.inductDecl iv.levelParams iv.numParams types false)
    -- the elaborator of recursive functions compiles them
    compileDecls (types.map (·.name)).toArray
    for t in types do
      mkRecOn t.name
      mkCasesOn t.name
    if iv.isRec then
      for t in types do mkBelow t.name
      for t in types do mkBRecOn t.name

end

/-- The result of the generator. -/
structure Generated where
  /-- The new term. -/
  main : Expr
  /-- The new constants, each with the old one. -/
  consts : List (Name × Name)
  blocks : Array Block
  bodies : NameMap DefinitionVal

/-- **The program without nested types.** The new declarations are in the environment afterwards. -/
def generate (e : Expr) : MetaM Generated := do
  let act : GenM Expr := do
    for c in e.getUsedConstants do ensureBlock c
    tr e
  -- the kernel checks each declaration at once, so that one that it does not accept is a refusal here and no message later
  let (main, s) ← withOptions (Elab.async.set · false) <| (act.run #[]).run {}
  return { main, consts := s.clones.toList.map fun (k, n) => (n, k.const), blocks := s.blocks, bodies := s.bodies }

end Middle.NestFront
