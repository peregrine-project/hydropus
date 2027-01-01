import Lean

/-!
# Instances and `@[inline]` functions in kernel terms

The front `.kernel` starts from the kernel terms, in which `a[i]!` is a projection of an instance of the class `GetElem?`, and a loop is a function of a
monad. Lean's compiler unfolds both before it compiles. `unfoldC env e` does it for the term `e`: a projection of a class applied to an instance that
unfolds to a constructor becomes the field, and a function that is `@[inline]` or `@[reducible]` becomes its value.

The result is equal to `e` by definition, and nothing here is trusted: `Repl.replace` takes the function as its parameter `clean`, and Lean's kernel
checks each copy that it makes.

Call by value evaluates an argument once. So an argument that is no variable or constant and that the value uses more than once becomes a `let`.-/

open Lean

namespace Middle.Inline.Arr.Unfold

/-- The number of uses of the variable `k`, up to 2. -/
partial def uses (k : Nat) (e : Expr) : Nat :=
  if e.looseBVarRange ≤ k then 0 else match e with
  | .bvar i => if i == k then 1 else 0
  | .app f a => uses k f + uses k a
  | .lam _ _ b _ => 2 * uses (k + 1) b
  | .forallE .. => 0
  | .letE _ _ v b _ => uses k v + uses (k + 1) b
  | .mdata _ b | .proj _ _ b => uses k b
  | _ => 0

/-- Evaluation of the term takes no time. -/
def atom : Expr → Bool
  | .bvar _ | .fvar _ | .const .. | .lit _ | .sort _ | .lam .. | .forallE .. => true
  | .mdata _ e => atom e
  | _ => false

/-- `f as`, reduced; an argument that must be shared becomes a `let`. An instance is never shared: it is unfolded where it is used, and behind a `let`
`ctorOf` would not find its constructor. The value of `instHPow` uses its instance below a `fun`. -/
partial def betaL (f : Expr) (as : List Expr) : Expr := match as with
  | [] => f
  | a :: r => match f with
    | .lam n t b bi =>
      if bi.isInstImplicit || atom a || uses 0 b ≤ 1 then betaL (b.instantiate1 a) r
      else .letE n t a (betaL b (r.map (·.liftLooseBVars 0 1))) false
    | .mdata _ f => betaL f as
    | .letE n t v b nd => .letE n t v (betaL b (as.map (·.liftLooseBVars 0 1))) nd
    | f => mkAppN f as.toArray

/-- The type of a type, of a proposition or of a predicate. -/
def isKind : Expr → Bool
  | .forallE _ _ b _ => isKind b
  | .sort _ => true
  | _ => false

/-- The settings: the functions that stay, such as those of the table for arrays. -/
structure Ctx where
  env : Environment
  stays : Name → Bool

variable (x : Ctx)

/-- The value of `c`, if it has one that may be unfolded. -/
def valueOf (c : Name) (us : List Level) : Option Expr :=
  if x.stays c then none else match x.env.find? c with
    | some (.defnInfo d) => some (d.value.instantiateLevelParams d.levelParams us)
    | _ => none

/-- An instance, or a definition that Lean unfolds in the search for one. -/
def isInst (c : Name) : Bool :=
  Meta.isInstanceCore x.env c || (getReducibilityStatusCore x.env c matches .reducible | .implicitReducible)

/-- A definition that the compiler unfolds. It is not recursive. A `@[macro_inline]` function stays: the value of `ite` has a match on the proof of the
decision, whose type mentions the condition, and `Repl.replace` could not replace a function in it. The command unfolds these functions in a later step
(`Hyd/LazyArgs.lean`). Neither is a type or a proposition unfolded: it has no code, and the check of the new value would compare its literals. -/
def isInline (c : Name) : Bool :=
  !(Compiler.hasMacroInlineAttribute x.env c) && !((x.env.find? c).any (isKind ·.type)) && !(isAuxRecursor x.env c) &&
  (Compiler.hasInlineAttribute x.env c || (getReducibilityStatusCore x.env c matches .reducible)) &&
  !(x.env.contains (c ++ `eq_def)) && !(x.env.contains (Compiler.mkUnsafeRecName c)) &&
  !(Meta.Match.Extension.getMatcherInfo? x.env c).isSome

mutual
/-- The term as an application of a constructor. -/
partial def ctorOf (fuel : Nat) (e : Expr) : Option Expr :=
  if fuel == 0 then none else match e.getAppFn with
    | .const c us => match x.env.find? c with
      | some (.ctorInfo _) => some e
      | some (.defnInfo _) => match field? (fuel - 1) e with
        | some e => ctorOf (fuel - 1) e
        | none => if isInst x c then (valueOf x c us).bind fun v => ctorOf (fuel - 1) (betaL v e.getAppArgs.toList) else none
      | _ => none
    | .proj _ i s => (ctorOf (fuel - 1) s).bind fun s => (fieldAt s i).bind fun f => ctorOf (fuel - 1) (betaL f e.getAppArgs.toList)
    | .lam .. => if e.isApp then ctorOf (fuel - 1) (betaL e.getAppFn e.getAppArgs.toList) else none
    | .mdata _ f => ctorOf (fuel - 1) (mkAppN f e.getAppArgs)
    | _ => none

/-- The field `i` of an application of a constructor. -/
partial def fieldAt (s : Expr) (i : Nat) : Option Expr := match s.getAppFn with
  | .const c _ => match x.env.find? c with
    | some (.ctorInfo v) => s.getAppArgs[v.numParams + i]?
    | _ => none
  | _ => none

/-- A projection of a class that is applied to an instance with a known constructor. -/
partial def field? (fuel : Nat) (e : Expr) : Option Expr := match e.getAppFn with
  | .const c _ => do
    let p ← x.env.getProjectionFnInfo? c
    guard p.fromClass
    let as := e.getAppArgs
    let s ← ctorOf (fuel - 1) (← as[p.numParams]?)
    let f ← fieldAt s p.i
    return betaL f (as.toList.drop (p.numParams + 1))
  | _ => none
end

/-! ### Conditions

In `if f x = 3 then …` the condition is a type. `Repl.replace` changes no types, so there it cannot replace `f` in the decision of the condition.
`nameArgs` writes `let y := f x; if y = 3 then …`, which has the same value by definition. -/

/-- The result is the decision of a proposition. -/
partial def decides : Expr → Bool
  | .forallE _ _ b _ => decides b
  | .mdata _ b => decides b
  | e => [``Decidable, ``DecidableEq, ``DecidablePred, ``DecidableRel, ``DecidableLT, ``DecidableLE].any e.getAppFn.isConstOf

/-- `y ()` for the variable `d`: an argument that is evaluated later. -/
def later (d : Nat) : Expr := .app (.bvar d) (.const ``Unit.unit [])

/-- `e` below `d` binders with the variable `d` for the term `u`, or `later d`; `e` and `u` have no such variable. -/
partial def abstractAt (u : Expr) (late : Bool) (d : Nat) (e : Expr) : Expr :=
  if e == u.liftLooseBVars 0 d then if late then later d else .bvar d else match e with
  | .app f a => .app (abstractAt u late d f) (abstractAt u late d a)
  | .lam n t b bi => .lam n (abstractAt u late d t) (abstractAt u late (d + 1) b) bi
  | .forallE n t b bi => .forallE n (abstractAt u late d t) (abstractAt u late (d + 1) b) bi
  | .letE n t v b nd => .letE n (abstractAt u late d t) (abstractAt u late d v) (abstractAt u late (d + 1) b) nd
  | .mdata m b => .mdata m (abstractAt u late d b)
  | .proj s i b => .proj s i (abstractAt u late d b)
  | e => e

/-- The arguments of the decision `e` that are evaluated and are no variables: the argument, its type, and whether the program may not evaluate it. In a
decision of `p ∧ q` or `p ∨ q` these are the arguments of `q`. -/
partial def dataArgs (late : Bool) (e : Expr) : List (Expr × Expr × Bool) := match e.getAppFn with
  | .const c us => match x.env.find? c with
    | some ci => if decides ci.type then go late (ci.type.instantiateLevelParams ci.levelParams us) e.getAppArgs.toList else []
    | none => []
  | _ => []
where
  named (a : Expr) : Bool := atom a || (match a with | .app (.bvar _) (.const ``Unit.unit _) => true | _ => false)
  go (late : Bool) (ty : Expr) (as : List Expr) : List (Expr × Expr × Bool) := match as, ty with
    | a :: r, .forallE _ t b _ =>
      if t.getAppFn.isConstOf ``Decidable then dataArgs late a ++ go true (b.instantiate1 a) r
      else (if t.isSort || t.isForall || named a then [] else [(a, t, late)]) ++ go late (b.instantiate1 a) r
    -- `DecidableEq α`, `DecidableLT α`, `DecidableLE α`: two arguments of the type `α`
    | as, .app .. => if ty.getAppFn.isConstOf ``DecidablePred || ty.getAppFn.isConstOf ``DecidableRel then []
      else (as.filter (!named ·)).map fun a => (a, ty.getAppArgs[0]!, late)
    | _, _ => []

/-- `ite`, `dite` or `decide` with a name for an argument of the decision. If the program may not evaluate it, the name is a function. -/
def nameArgs (e : Expr) : Expr :=
  if !([``ite, ``dite, ``Decidable.decide].any e.getAppFn.isConstOf) then e else
  let i := if e.getAppFn.isConstOf ``Decidable.decide then 1 else 2
  match (e.getAppArgs[i]?).map (dataArgs x false) with
  | some ((u, t, late) :: _) =>
    let u' := u.liftLooseBVars 0 1
    let b := abstractAt u' late 0 (e.liftLooseBVars 0 1)
    if late then .letE `y (.forallE `u (.const ``Unit []) (t.liftLooseBVars 0 1) .default) (.lam `u (.const ``Unit []) u' .default) b false
    else .letE `y t u b false
  | _ => e

/-- `nameArgs` for each argument. A decision has few. -/
def nameAll : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match nameArgs x e with
    | .letE m t u b nd => .letE m t u (nameAll n b) nd
    | e => e

/-- **The step.** `fuel` is the depth to which functions are unfolded in the values of others. -/
partial def go (fuel : Nat) (e : Expr) : Expr := match e with
  | .app .. =>
    let head (_ : Unit) : Expr := nameAll x 8 (mkAppN (go fuel e.getAppFn) (e.getAppArgs.map (go fuel)))
    if fuel == 0 then head () else match e.getAppFn with
      | .const c us => match if x.stays c then none else field? x 64 e with
        | some e' => go (fuel - 1) e'
        | none => if isInline x c then match valueOf x c us with
            | some v => go (fuel - 1) (betaL v e.getAppArgs.toList)
            | none => head ()
          else head ()
      | .lam .. => go (fuel - 1) (betaL e.getAppFn e.getAppArgs.toList)
      | _ => head ()
  -- the type too: in `if h : c then …` it is the condition, and `Repl.replace` needs the same term in both places
  | .lam n t b bi => .lam n (go fuel t) (go fuel b) bi
  | .letE n t v b nd => .letE n t (go fuel v) (go fuel b) nd
  | .mdata d b => .mdata d (go fuel b)
  | .proj s i b => .proj s i (go fuel b)
  | e => e

end Unfold

/-- `(fun x => b) a` reduced where `a` is a variable or a constant. The motive of an unfolded `match` has such applications, and `casesB` reads the motive. -/
partial def betaAtoms (e : Expr) : Expr := e.replace fun e =>
  let small : Expr → Bool | .bvar _ | .fvar _ | .const .. | .lit _ | .sort _ => true | _ => false
  match e with
  | .app .. => if e.getAppFn.isLambda && (e.getAppArgs[0]?.map small).getD false then
      match e.getAppFn with
      | .lam _ _ b _ => some (betaAtoms (mkAppN (b.instantiate1 e.getAppArgs[0]!) (e.getAppArgs.extract 1 e.getAppNumArgs)))
      | _ => none
    else none
  | _ => none

/-- The definitions that the step may unfold, and the classes, which a projection needs: the check that a new value is equal to the old one uses them. -/
def unfoldsC (env : Environment) (stays : Name → Bool) (c : Name) : Bool :=
  let x : Unfold.Ctx := ⟨env, stays⟩
  let ofClass : Bool := match env.find? c with
    | some (.inductInfo _) => isClass env c
    | some (.ctorInfo v) => isClass env v.induct
    | some (.recInfo v) => v.all.any (isClass env)
    | _ => false
  !stays c && (Unfold.isInst x c || Unfold.isInline x c || (Meta.Match.Extension.getMatcherInfo? env c).isSome || ofClass ||
    ((env.getProjectionFnInfo? c).map (·.fromClass)).getD false)

/-- The `@[inline]` functions of which the theorems speak that the term uses. -/
def ofProofs (env : Environment) (e : Expr) : NameSet :=
  e.getUsedConstants.foldl (init := {}) fun s c => match env.find? c with
    | some (.thmInfo t) => t.type.getUsedConstants.foldl (fun s d => if Compiler.hasInlineAttribute env d then s.insert d else s) s
    | _ => s

/-- **The term with its instances and `@[inline]` functions unfolded.** The functions `stays` are not, and neither is a function of which a proof in the
term speaks: in `Char.mk (f x) (h x)` the type of `h x` has `f x`, and a check that this is the new term may have to compute with words. -/
def unfoldC (env : Environment) (stays : Name → Bool) (e : Expr) : Expr :=
  let named := ofProofs env e
  Unfold.go ⟨env, fun c => stays c || named.contains c⟩ 64 e

end Middle.Inline.Arr
