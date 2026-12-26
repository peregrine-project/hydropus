import LeanToLambdaBox.Erasure.Pure
import Lean.Compiler.CSimpAttr
import Lean.Meta.Match.MatcherInfo

/-!
# Arguments that Lean does not evaluate

Lean's compiler unfolds the functions with the attribute `@[macro_inline]` before it fixes the order of evaluation, so `if c then t else e`
runs one branch. In the kernel terms these are calls, and call by value evaluates all their arguments. The step `lazyArgs` unfolds them in
a kernel term, before the front. It is `Erasure.inlineMacros`, which the front already applies to the compiled bodies of recursive
functions, over a table of bodies (`macroTable`) in place of the view.

**The table** has no list of names:

* A function with the attribute has its own value as its body.
* A function with a `@[csimp]` replacement that has the attribute has the value of the replacement. In Lean 4.37 `&&` and `||` are of this
  kind: `Bool.and` is defined with `Bool.rec`, whose two cases call by value evaluates first, and has no attribute.
* In a body the auxiliary functions of `match` are unfolded (`unfoldMatchers`). `Option.or a b` matches on `a` and `b`, so `b` is an
  argument of such a function.

The table is not trusted: the caller asks the kernel whether the old and the new term are equal by definition (`DriverFront.lean`).
-/

open Lean Erasure

namespace Middle.Inline.Hyd.LazyArgs

/-- The functions that are unfolded, with their bodies. -/
abbrev Table := Name → Option DefinitionVal

/-- The view that `inlineMacros` reads: the table and nothing else. -/
def tableView (tab : Table) : EnvView where
  find? c := (tab c).map .defnInfo
  isExtern _ := false
  inlineAttr? c := (tab c).map fun _ => .macroInline
  implementedBy? _ := none

/-- **The step**: `e` with the functions of the table unfolded, at every place and also in what an unfolding brings in. -/
def lazyArgs (tab : Table) (e : Expr) : Expr := inlineMacros (tableView tab) macroInlineFuel e

/-- `e` mentions a function of the table. -/
def mentionsTable (tab : Table) (e : Expr) : Bool :=
  (e.find? fun | .const c _ => (tab c).isSome | _ => false).isSome

/-! ## The table of an environment -/

/-- The definition that Lean's compiler unfolds where a term has `c`: `c` itself, or its `@[csimp]` replacement. -/
def macroOf (env : Environment) (c : Name) : Option Name :=
  let g := ((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName) |>.getD c
  if Compiler.hasMacroInlineAttribute env g then some g else none

/-- `f as` with a λ of `f` reduced if its variable does not occur or its argument is a constant, such as the `()` that a `match` gives to
an alternative without variables. Another argument stays an argument: it is evaluated once, where the body may use it twice. -/
def betaConst (f : Expr) : List Expr → Expr
  | List.nil => f
  | .cons a as => match f with
    | .lam _ _ b _ => if !b.hasLooseBVar 0 || a.isConst then betaConst (b.instantiate1 a) as else mkAppN f (a :: as).toArray
    | f => mkAppN f (a :: as).toArray

/-! ### An argument that the body uses twice

`@[macro_inline] def orVal (b d) := if b = 0 then d else b`: unfolding puts the term for `b` in the test and in a branch, and call by value
would evaluate it twice. Lean's compiler shares equal terms afterwards. Here the body of the table gets a `let` for such a parameter, at the
innermost place that has all its uses and where call by value evaluates it anyway, so nothing is evaluated that was not before. -/

/-- `T.casesOn` with all its arguments: the position of the major premise and the number of arguments. -/
def casesOnShape (env : Environment) (f : Expr) : Option (InductiveVal × Nat × Nat) := match f with
  | .const (.str T "casesOn") _ => match env.find? T with
    | some (.inductInfo i) => some (i, i.numParams + 1 + i.numIndices, i.numParams + 1 + i.numIndices + 1 + i.ctors.length)
    | _ => none
  | _ => none

/-- The result of a type, under its Πs. -/
def resultOf : Expr → Expr
  | .forallE _ _ b _ => resultOf b
  | .mdata _ e => resultOf e
  | e => e

/-- The arguments `as` of the constant `c` that are evaluated: without the types and the proofs, as far as the type of `c` shows them. None
if `c` is a theorem. -/
def evaluated (env : Environment) (c : Name) (as : Array Expr) : Array Expr := Id.run do
  let some ci := env.find? c | return as
  if ci matches .thmInfo _ then return #[]
  let mut ty := ci.type
  let mut binders : Array Expr := #[]
  let mut out := #[]
  for a in as do
    let .forallE _ t b _ := ty | out := out.push a; continue
    let r := resultOf t
    let rec depth : Expr → Nat | .forallE _ _ b _ => depth b + 1 | _ => 0
    let erased := r.isSort || match r.getAppFn with
      | .const d _ => match env.find? d with
        | some di => (resultOf di.type).isProp
        | none => false
      | .bvar k =>
        -- the parameter before this one that is the type or the family of it
        let k := k - depth t
        k < binders.size && (resultOf binders[binders.size - 1 - k]!).isProp
      | _ => false
    unless erased do out := out.push a
    binders := binders.push t
    ty := b
  return out

/-- The uses of the variable `x` in `e`, without those in types and proofs (`evaluated`) and in the motive of a `casesOn`. -/
partial def uses (env : Environment) (x : FVarId) (e : Expr) : Nat := match e with
  | .fvar y => if x == y then 1 else 0
  | .app .. =>
    let as := match casesOnShape env e.getAppFn with
      | some (_, major, n) => if e.getAppNumArgs < n then e.getAppArgs else e.getAppArgs.extract major e.getAppNumArgs
      | none => match e.getAppFn with
        | .const c _ => evaluated env c e.getAppArgs
        | _ => e.getAppArgs
    as.foldl (fun n a => n + uses env x a) (uses env x e.getAppFn)
  | .lam _ _ b _ => uses env x b
  | .letE _ _ v b _ => uses env x v + uses env x b
  | .mdata _ b | .proj _ _ b => uses env x b
  | _ => 0

/-- Call by value evaluates `x` where it evaluates `e`. `false` if in doubt, also for a use as a function. -/
partial def surely (env : Environment) (x : FVarId) (e : Expr) : Bool := match e with
  | .fvar y => x == y
  | .app .. =>
    let as := e.getAppArgs
    match casesOnShape env e.getAppFn with
    | some (_, major, n) => as.size ≥ n && (surely env x as[major]! || (as.extract n as.size).any (surely env x))
    | none => (match e.getAppFn with | .const c _ => evaluated env c as | _ => as).any (surely env x)
  | .letE _ _ v b _ => surely env x v || surely env x b
  | .mdata _ b | .proj _ _ b => surely env x b
  | _ => false

/-- `e` with a `let` for `x : ty`, if it uses `x` more than once. -/
partial def shareIn (env : Environment) (x : FVarId) (ty : Expr) (e : Expr) : Expr :=
  if uses env x e ≤ 1 then e else
  let here (_ : Unit) := if surely env x e then .letE `x ty (.fvar x) ((e.liftLooseBVars 0 1).abstract #[.fvar x]) false else e
  let rec under (e : Expr) : Expr := match e with
    | .lam n t b bi => .lam n t (under b) bi
    | e => shareIn env x ty e
  match e with
  | .mdata d b => .mdata d (shareIn env x ty b)
  | .letE n t v b nd => if uses env x v > 0 then here () else .letE n t v (shareIn env x ty b) nd
  | .app .. => match casesOnShape env e.getAppFn with
    | some (_, major, n) =>
      let as := e.getAppArgs
      if as.size < n || uses env x as[major]! > 0 || (as.extract n as.size).any (uses env x · > 0) then here () else
      mkAppN e.getAppFn (as.mapIdx fun i a => if i > major then under a else a)
    | none => here ()
  | _ => here ()

/-- The value `f` with a `let` for each parameter that is used more than once and whose argument in `as` may need work. A parameter without
an argument counts as one. Functions are not shared: their uses are calls. -/
partial def shareParams (env : Environment) (f : Expr) (as : List Expr) (k : Nat := 0) : Expr := match f with
  | .lam n t b bi =>
    let x : FVarId := ⟨(`_lazy).num k⟩
    let b := shareParams env (b.instantiate1 (.fvar x)) as.tail (k + 1)
    let cheap := match as.head? with
      | some a => a.isFVar || a.isBVar || a.isConst || a.isLambda || a.isRawNatLit
      | none => false
    -- the other parameters come first
    let rec under : Expr → Expr
      | .lam n t b bi => .lam n t (under b) bi
      | b => shareIn env x t b
    let b := if cheap || t.isForall || t.isSort then b else under b
    .lam n t (b.abstract #[.fvar x]) bi
  | f => f

/-! ### Matchers -/

/-- `T.rec` without recursion as `T.casesOn`, and a last argument `else` of the result moved into the cases. The auxiliary function
`_sparseCasesOn` of a `match` with a case for the other constructors has this form. `u` is the level of its motive. -/
def recToCases (env : Environment) (u : Level) (e : Expr) : Option Expr := do
  let .const (.str T "rec") ls := e.getAppFn | none
  let some (.inductInfo i) := env.find? T | none
  let some (.recInfo r) := env.find? (T.str "rec") | none
  let as := e.getAppArgs
  let major := r.numParams + r.numMotives + r.numMinors + r.numIndices
  guard (r.numMotives == 1 && r.numMinors == i.ctors.length && as.size == major + 2)
  let other := as[major + 1]!
  -- the motive `fun is t => (p → M) → M` becomes `fun is t => M`
  let rec motive (n : Nat) (m : Expr) : Option Expr := match n, m with
    | 0, .forallE _ _ b _ => if b.hasLooseBVar 0 then none else some (b.lowerLooseBVars 1 1)
    | n + 1, .lam x t b bi => (motive n b).map fun b => .lam x t b bi
    | _, _ => none
  -- a case `fun fields ihs else => b` becomes `fun fields => b`
  let rec case (fields ihs : Nat) (o m : Expr) : Option Expr := match fields, m with
    | fields + 1, .lam x t b bi => (case fields ihs (o.liftLooseBVars 0 1) b).map fun b => .lam x t b bi
    | 0, m =>
      let rec drop : Nat → Expr → Option Expr
        | 0, m => some (m.beta #[o]).headBeta
        | k + 1, .lam _ _ b _ => if b.hasLooseBVar 0 then none else drop k (b.lowerLooseBVars 1 1)
        | _, _ => none
      drop ihs m
    | _, _ => none
  let mo ← motive (r.numIndices + 1) as[r.numParams]!
  let mut cases := #[]
  for (c, j) in i.ctors.zipIdx do
    let some (.ctorInfo cv) := env.find? c | none
    let m := as[r.numParams + 1 + j]!
    -- the binders of the minor premise in the type of the recursor: the fields, then the induction hypotheses
    let rec binder : Nat → Expr → Option Expr
      | 0, .forallE _ t _ _ => some t
      | k + 1, .forallE _ _ b _ => binder k b
      | _, _ => none
    let rec arity : Expr → Nat | .forallE _ _ b _ => arity b + 1 | _ => 0
    let n := arity (← binder (r.numParams + 1 + j) r.type)
    cases := cases.push (← case cv.numFields (n - cv.numFields) other m)
  let ps := as.extract 0 r.numParams
  let is := as.extract (r.numParams + 1 + r.numMinors) (major + 1)
  return mkAppN (.const (T.str "casesOn") (u :: ls.tail)) (ps ++ #[mo] ++ is ++ cases)

/-- `c` is an auxiliary function `_sparseCasesOn_i` of a `match`. -/
def isSparse (c : Name) : Bool := match c with
  | .str _ s => s.startsWith "_sparseCasesOn_"
  | _ => false

/-- `e` with the auxiliary functions of `match` unfolded. -/
partial def unfoldMatchers (env : Environment) (e : Expr) : Expr :=
  e.replace fun e => match e.getAppFn with
    | .const c us =>
      let sparse := isSparse c
      if (Meta.Match.Extension.getMatcherInfo? env c).isNone && !sparse then none else match env.find? c with
        | some (.defnInfo d) =>
          let v := d.value.instantiateLevelParams d.levelParams us
          let as := e.getAppArgs
          if sparse then
            -- its value takes the last argument `else` after the recursor
            (recToCases env (us.headD .zero) (v.beta as)).map (unfoldMatchers env)
          else
          let v := unfoldMatchers env (v.beta as)
          some (v.replace fun x => if x.getAppFn.isLambda && x.isApp then
            some (betaConst x.getAppFn x.getAppArgs.toList) else none)
        | _ => none
    | _ => none

/-! ### The table -/

/-- The table, with `fuel` as the depth to which functions of the table occur in the bodies of others. -/
def macroTableN (env : Environment) : Nat → Table
  | 0, _ => none
  | fuel + 1, c => do
    let g ← macroOf env c
    let some (.defnInfo d) := env.find? g | none
    let v := unfoldMatchers env d.value
    -- the functions of the table in the body are unfolded here, so that it is visible what is evaluated
    let inner := macroTableN env fuel
    let v := if mentionsTable inner v then lazyArgs inner v else v
    return { d with value := shareParams env v List.nil }

/-- **The table of an environment.** -/
def macroTable (env : Environment) : Table := macroTableN env 8

/-- The entries of a table that have been computed. -/
abbrev Cache := Std.HashMap Name (Option DefinitionVal)

/-- The cache with the entries for the names `todo` and for those that the bodies mention. -/
partial def Cache.close (tab : Table) (m : Cache) : List Name → Cache
  | List.nil => m
  | .cons c cs => if m.contains c then close tab m cs else
    let d := tab c
    close tab (m.insert c d) (((d.map (·.value.getUsedConstants.toList)).getD List.nil) ++ cs)

/-- The table that a cache holds. -/
def Cache.table (m : Cache) : Table := fun c => (m.get? c).join

end Middle.Inline.Hyd.LazyArgs
