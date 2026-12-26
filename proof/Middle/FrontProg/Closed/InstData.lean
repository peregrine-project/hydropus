import Middle.FrontProg.InstData
import Middle.FrontProg.EqDef

/-!
# The data of the test programs

The compiled body of a recursive definition is the right-hand side of Lean's theorem `f.eq_def`, for every
definition of the closure (`EqDef.lean`); Lean's own companions are not read.

The command `#fh_prog x := c N` defines, from the elaboration environment, the data of the checker's
input for the program `c N`. It adds declarations whose names begin with the given name `x`:

* `x_names`: the names of the program `P` in the order the checker reads (`ProgEnv`'s order,
  newest first): the closure of `c` under the constants of types and values (an inductive type
  with its constructors and recursor, a definition with its compiled pre-definition's constants),
  ordered by a depth-first search, each single-sort block as `IndBlock.decls` orders it (the
  recursor, the constructors, the type);
* `x_decls`, `x_ext`, `x_inl`: the declarations of that closure, of the two fragment tests'
  closures of `#fp_view` and of the bodies at the keys `f._unsafe_rec`, the `@[extern]` names and the inline
  attributes, as literals (`viewOf` makes the view of them).

The order is computed by compiled code and is not trusted: the checker `frontGen` accepts it only
if every step of `ProgEnv` is checked.
-/

open Lean Elab Command Erasure EraseProof Middle.FrontProg.Inst

namespace Middle.FrontProg.Closed.Inst

/-- The constants a declaration depends on in `ProgEnv`'s order (for a member of an inductive
block, the block's other members are handled by `blockOf`). -/
def depsOf (env : EnvView) (ci : ConstantInfo) : List Name :=
  let pre : List Name := match env.find? (ci.name ++ `_unsafe_rec) with
    | some u => (u.value?.map (·.getUsedConstants.toList)).getD []
    | none => []
  let base := ci.type.getUsedConstants.toList ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
  (base ++ pre.map fun c => (Compiler.isUnsafeRecName? c).getD c).filter (· != ci.name)

/-- The inductive type whose block a constant belongs to. -/
def blockOf (env : EnvView) (n : Name) : Option Name :=
  match env.find? n with
  | some (.inductInfo iv) => some iv.name
  | some (.ctorInfo cv) => some cv.induct
  | some (.recInfo rv) => rv.all.head?
  | some (.quotInfo _) => some ``Quot
  | _ => none

/-- Depth-first search: the closure in dependency order, oldest first. -/
partial def visit (env : EnvView) (n : Name) : StateM (NameSet × Array Name) Unit := do
  let n := (blockOf env n).getD n
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match env.find? n with
  | some (.inductInfo iv) =>
    let members : List Name := iv.name :: iv.ctors ++ [mkRecName iv.name]
    for m in members do
      if let some ci := env.find? m then
        for d in depsOf env ci do
          if !members.contains d then visit env d
    -- oldest first: the type, the constructors from the last, the recursor
    modify fun (s, a) => (s, (a.push iv.name).append iv.ctors.reverse.toArray |>.push (mkRecName iv.name))
  | some (.quotInfo _) =>
    -- the four constants are one entry of `ProgEnv`, after `Eq`
    visit env ``Eq
    modify fun (s, a) => (s, a ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind])
  | some ci =>
    for d in depsOf env ci do
      if d != n then visit env d
    modify fun (s, a) => (s, a.push n)
  | none => pure ()

/-- The view of the environment with the bodies of the rule of `EqDef.lean` for the closure of `cn` that
`visit` computes: the view over which `#fh_prog` orders the program of `cn`. -/
def visitView (cn : Name) : MetaM EnvView := do
  let b ← EqDef.closeBodies fun view => ((visit view cn).run ({}, #[])).2.2.toList
  return EqDef.viewWith (← getEnv) b.bodies

/-- `#fh_prog x := c N`. -/
elab "#fh_prog " x:ident " := " c:ident n:num : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let e : Lean.Expr := .app (.const cn List.nil) (.lit (.natVal n.getNat))
  let cfgP : ErasureConfig := { cfgK with nat := .peano }
  -- the names of the program and of the closures of the two fragment tests, over a view
  let closures (view : EnvView) : List Name × List Name :=
    let ((), (_, order)) := (visit view cn).run ({}, #[])
    let names := order.toList.reverse
    let dM := match collectDepsMachine view cfgK e with | .ok d => d | .error _ => []
    let dP := match collectDeps view cfgP e with | .ok d => d | .error _ => []
    (names, (names ++ (dM ++ dP).map (·.name)).eraseDups)
  -- the bodies of the recursive definitions, by the rule of `EqDef.lean`
  let bodies ← liftTermElabM <| EqDef.closeBodies fun view => (closures view).2
  let env ← getEnv
  let view := EqDef.viewWith env bodies.bodies
  let (names, names0) := closures view
  let missing := bodies.missing.filter fun (m, _) => names0.contains m
  unless missing.isEmpty do
    logInfo m!"recursive definitions without an equation `eq_def`, compiled through their kernel value: {missing}"
  -- a body is left out where the source semantics cannot use it; the function then goes through its
  -- kernel value
  let under := EqDef.unsaturated view cfgK names0 (List.cons e List.nil)
  unless under.isEmpty do
    logInfo m!"used with too few arguments, so compiled through `brecOn`: {under}; the η step of `#k16` \
      (`#own_prog {c}`) makes a copy that uses their bodies"
  let extra := names0.filterMap fun m =>
    let u := m ++ `_unsafe_rec
    if (view.find? u).isSome && !under.contains m then some u else none
  -- the `@[macro_inline]` definitions that `preDef?` inlines in the bodies
  let comps := extra.filterMap fun u => match view.find? u with
    | some (.defnInfo d) => some d.value
    | _ => none
  let macros := (macroInlineClosure (EnvView.ofEnvironment env) 10000 comps List.nil).filter
    fun m => !names0.contains m
  let all := names0 ++ extra ++ macros
  let D := all.filterMap view.find?
  let ext := all.filter (Lean.isExtern env)
  let inl := all.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)
  let ns ← getCurrNamespace
  let mk (suffix : String) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name := ns ++ x.getId.appendAfter suffix, levelParams := List.nil, type := ty, value := val,
        hints := .abbrev, safety := .safe }
  mk "_names" (toTypeExpr (List Name)) (toExpr names)
  mk "_decls" (toTypeExpr (List ConstantInfo)) (toExpr D)
  mk "_ext" (toTypeExpr (List Name)) (toExpr ext)
  mk "_inl" (toTypeExpr (List (Name × Compiler.InlineAttributeKind))) (toExpr inl)
  logInfo m!"{names.length} declarations in P, {D.length} in the view"

#fh_prog unitP := Middle.FrontProg.Inst.m3_unit 0
#fh_prog arithP := Perf.Arith.benchArith 1

end Middle.FrontProg.Closed.Inst
