import LeanToLambdaBox.Erasure
import LeanToLambdaBox.Erasure.Collect
import LeanToLambdaBox.Erasure.Pure
import LeanToLambdaBox.Erasure.Route6Test

/-!
# The fragment test

`collectDeps view cfg e` computes the closure of the program `e`: the declarations that the pure
traversal reads, starting from the constants of `e`. It fails with `outOfFragment` when the closure
holds something that the correctness theorems do not cover (its docstring lists the cases), and
with `nameCollision` when two declarations would have one λ□ name. `erasePure` erases a program
over this closure. `collectDepsMachine` is the same test for the setting `nat := .machine`, which
erases `Nat` to machine integers. This file contains definitions only.
-/

open Lean

namespace Erasure

/-! ## The fragment test -/

/-- The constants of an expression, with `Nat` for a Nat literal, or the first exclusion: a free
variable, a metavariable, a level metavariable, a string literal, and under `nat := .machine` a Nat
literal or one of `Nat.zero`, `Nat.succ`, `Int.ofNat`, `Int.negSucc`, `Nat.casesOn`,
`Int.casesOn` (which the traversal turns into primitive integers). The structure name of a
projection is a constant of the expression, as the inductive of a projection is a global
dependency in MetaRocq. Reference: MetaRocq's `term_global_deps` (`MR E/EAstUtils.v:406`, its case
`tProj` at `:422`), on the source side. -/
def exprConsts (cfg : ErasureConfig) : Expr → Except EraseError (List Name)
  | .bvar _ => pure []
  | .fvar _ => throw (.outOfFragment "free variable")
  | .mvar _ => throw (.outOfFragment "metavariable")
  | .sort u => if u.hasMVar' then throw (.outOfFragment "level metavariable") else pure []
  | .const c us =>
    if us.any (·.hasMVar') then throw (.outOfFragment "level metavariable")
    else match cfg.nat with
      | .machine =>
        if [``Nat.zero, ``Nat.succ, ``Int.ofNat, ``Int.negSucc, ``Nat.casesOn, ``Int.casesOn].contains c
        then throw (.outOfFragment s!"{c} under nat := .machine") else pure [c]
      | .peano | .peanoLit => pure [c]
  | .app f a => return (← exprConsts cfg f) ++ (← exprConsts cfg a)
  | .lam _ t b _ | .forallE _ t b _ => return (← exprConsts cfg t) ++ (← exprConsts cfg b)
  | .letE _ t v b _ =>
    return (← exprConsts cfg t) ++ (← exprConsts cfg v) ++ (← exprConsts cfg b)
  | .lit (.natVal _) => match cfg.nat with
    | .machine => throw (.outOfFragment "Nat literal under nat := .machine")
    | .peano => pure [``Nat]
    | .peanoLit => throw (.outOfFragment "Nat literal under nat := .peanoLit")
  | .lit (.strVal _) => throw (.outOfFragment "string literal")
  | .mdata _ e => exprConsts cfg e
  | .proj S _ e => return S :: (← exprConsts cfg e)

/-- The level is not zero under every assignment of its parameters `lps`: it is never zero when
every parameter is `1` (whether a level is zero depends only on which parameters are zero,
monotonically). Reference: none. -/
def mayBeNonZero (lps : List Name) (u : Level) : Bool :=
  (Pure.instLevel lps (lps.map fun _ => .succ .zero) u).isNeverZero

/-- The sort of an inductive type is written `Prop` or is never zero; otherwise `false` when it
may be both zero and not zero, and an exclusion when it is zero under every assignment without
being written `Prop` (the propositional flag of `register_inductive` reads the written sort) or
the type is not an arity. Reference: none. -/
def sortDecided (iv : InductiveVal) : Except EraseError Bool :=
  match arityShape iv.type with
  | some (_, .zero) => pure true
  | some (_, u) =>
    if u.isNeverZero then pure true
    else if mayBeNonZero iv.levelParams u then pure false
    else throw (.outOfFragment s!"inductive {iv.name} whose sort is Prop but not written Prop")
  | none => throw (.outOfFragment s!"inductive {iv.name} whose type is not an arity")

/-- Lookup through the view, only of a declaration of that name. -/
def viewFind (view : EnvView) (n : Name) : List ConstantInfo :=
  ((view.find? n).filter (·.name == n)).toList

/-- Whether the recursor `r`, given the inductive types of its block and their constructors, has
the block shape of the recursors in the fragment (the other shapes are those of `recShapeIdxInFragment` and `recShapeIdxIhInFragment`):
its block is a block of inductive types (one type or a
mutual block; every member of `r.all` found as an inductive) without indices, which eliminates into every sort (`r` has a universe parameter more
than each inductive of the block), and in each minor premise (`recShape` of `r`'s type) the
induction hypotheses take no arguments and are about the last fields of the constructor, in order
(the recursive fields come last and are not functions). Reference: none. -/
def recShapeInFragment (r : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) :
    Bool :=
  ivs.length == r.all.length && r.numIndices == 0 &&
    ivs.all (fun iv => iv.numIndices == 0 && r.levelParams.length != iv.levelParams.length) &&
      match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
      | some (_, minors) => minors.all fun mi =>
        mi.ihs.map (fun h => (h.field, h.binders)) ==
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])
      | none => false

/-- Whether the recursor `r`, given the inductive type of its block and its constructors, has the
indexed shape of the fragment: its block is one inductive type with indices, which eliminates into
every sort (`r` has a universe parameter more than the inductive), and no minor premise (`recShape`
of `r`'s type) has an induction hypothesis. The fragment admits a recursor in this shape or in
those of `recShapeInFragment` and `recShapeIdxIhInFragment` (`declExclusion`). Reference: none. -/
def recShapeIdxInFragment (r : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Bool :=
  ivs.length == 1 && r.all.length == 1 && decide (0 < r.numIndices) &&
    ivs.all (fun iv => r.levelParams.length != iv.levelParams.length) &&
      match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
      | some (_, minors) => minors.all fun mi => mi.ihs.isEmpty
      | none => false

/-- Whether the recursor `r`, given the inductive type of its block and its constructors, has the
indexed shape with induction hypotheses: its block is one inductive type with indices, which
eliminates into every sort (`r` has a universe parameter more than the inductive), and in each
minor premise (`recShape` of `r`'s type) the induction hypotheses take no arguments and are about
the last fields of the constructor, in order (`recShapeInFragment`'s condition on the minors). It
admits the recursors of `recShapeIdxInFragment` and those of indexed families with recursive
fields (`Vec.rec`); the fragment admits a recursor in this shape (`declExclusion`). Reference:
none. -/
def recShapeIdxIhInFragment (r : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Bool :=
  ivs.length == 1 && r.all.length == 1 && decide (0 < r.numIndices) &&
    ivs.all (fun iv => r.levelParams.length != iv.levelParams.length) &&
      match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
      | some (_, minors) => minors.all fun mi =>
        mi.ihs.map (fun h => (h.field, h.binders)) ==
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])
      | none => false

/-- The alternatives of a generated `T.ctorIdx` (`mkCtorIdx`) are the literal constructor
indices: the `i`-th alternative of the `casesOn` is the literal `i` under the fields of the `i`-th
constructor (its `cidx` is `i`). -/
def ctorIdxAlts (view : EnvView) : List Name → List Expr → Nat → Bool
  | [], [], _ => true
  | c :: cs, a :: as, i => (match view.find? c with
      | some (.ctorInfo cv) => cv.cidx == i && (match peelLams cv.numFields a with
        | some (.lit (.natVal j)) => j == i
        | _ => false)
      | _ => false) && ctorIdxAlts view cs as (i + 1)
  | _, _, _ => false

/-- A definition `T.ctorIdx` that Lean generates for an inductive `T` with several constructors
(`Lean.mkCtorIdx`, `Lean/Meta/Constructions/CtorIdx.lean`): its `implemented_by` target is the
generated `T.ctorIdx._impl` (which reads the object's tag, `getObjTagNat`), and its value is
`fun params indices x => T.casesOn params motive indices x alt₀ … altₖ` with `altᵢ` the literal
`i` under the fields of the `i`-th constructor (`ctorIdxAlts`). The fragment test admits it
and the traversal erases this logical definition; that the implementation computes the same
index is Lean's guarantee of `mkCtorIdx`, not a hypothesis. Reference: none. -/
def genCtorIdx (view : EnvView) (d : DefinitionVal) : Bool :=
  match d.name with
  | .str T "ctorIdx" =>
    view.implementedBy? d.name == some (.str d.name "_impl") &&
    match view.find? T with
    | some (.inductInfo iv) =>
      match peelLams (iv.numParams + iv.numIndices + 1) d.value with
      | some body =>
        body.getAppFn.isConstOf (.str T "casesOn") &&
          ctorIdxAlts view iv.ctors (body.getAppArgs.toList.drop (iv.numParams + iv.numIndices + 2)) 0
      | none => false
    | _ => false
  | _ => false

/-- A definition of a mutual block that `visitMutual` erases as one λ□ fixpoint of the compiled
pre-definitions of its members: under `structural := .unsafeRec`, the definition is a
member of its block, and every member is a safe definition of the view with that name and that
block, with a compiled pre-definition (`preDef?`), whatever kind of recursion its kernel value has.
Reference: MetaRocq's mutual `tFix`, which `MR E/ErasureFunction.v:1309 erase_constant_body` erases (Lean's kernel has no mutual fixpoint; the block is that of the code generator's companions). -/
def mutualFix (view : EnvView) (cfg : ErasureConfig) (d : DefinitionVal) : Bool :=
  cfg.structural == .unsafeRec && d.all.contains d.name &&
    d.all.all fun m => match view.find? m with
      | some ci@(.defnInfo dm) =>
        dm.name == m && dm.all == d.all && dm.safety == .safe && (preDef? view cfg ci).isSome
      | _ => false

/-- The exclusions a declaration of the closure carries by itself.

**What of this is a limit for a program of Hydropus** (`collectDepsMachine` on the source of `RCBDriver.sourceAt`), with the reason:

* `unsafe`, `partial`: Lean's logic has no value for such a function. An `unsafe` declaration is not part of the
  logic, and a `partial` one is an opaque constant whose recorded value is a dummy.
* an opaque constant or an axiom with an `implemented_by` target: the logic does not say what the target computes.
  (A definition with a target is compiled as it is defined.)
* a nested inductive type: only the test of `compile_correct` excludes it; `compile_correct_nested` is the theorem.
* an `@[extern]` constructor under `extern := .preferAxiom`: its objects are made by code outside Lean.

The others do not occur there. In every value that is compiled, a recursor that is not in the shapes below is a
recursive function by its reduction rules (`RecBody.lean`), whatever its telescope is, so the shapes choose
between two translations. Definitions, theorems and opaque constants of a block are alone in the view, as in Lean's
kernel (`EqDef.viewWith`), or are one fixpoint (`mutualFix`). The type of an inductive type is an arity in the
view, by the kernel's reduction. For an inductive type whose sort may be `Prop` or not, `eliminatedUndecided` asks
that it has no field, and only for the theorem.

In detail: a recursor that the
traversal keeps as a constant (`recStaysConstant`, over the inductive types of its block and their
constructors, looked up through the view: a nested block, `Nat` or `Int` under `nat := .machine`,
an inductive whose sort may be `Prop` with a constructor field that is an index), or that has
none of the admitted shapes: `recShapeInFragment`, `recShapeIdxInFragment`,
`recShapeIdxIhInFragment`, or `recShapeGenE` together with `noRecCtorE` (a block without indices in
which every inductive type has a constructor without induction hypotheses; `collectDeps` then checks
`route6ViewE` as well); this is checked
only for a recursor the closure reads, not for one it adds as a companion; an `unsafe` or
`partial` definition, or a definition or an opaque with an `_unsafe_rec` companion (a `partial def` is an opaque whose value is a dummy, compiled through its
companion), except a definition whose value mentions a `brecOn` (`isStructuralRecursive`, which
every definition by structural recursion passes) under `structural := .kernel`, which both paths
erase through its kernel definition, and one that has a compiled pre-definition (`preDef?`: by
structural or well-founded recursion under `structural := .unsafeRec`), which both paths erase
through that pre-definition; a definition,
theorem or opaque of a mutual block (whose `all` is not the list of its own name alone), except a
definition of a block that `mutualFix` admits; an
`unsafe` opaque, axiom, inductive or constructor; an `implemented_by` target of a definition, an
opaque or an axiom, except the target `T.ctorIdx._impl` of a generated `T.ctorIdx`
(`genCtorIdx`), whose logical definition the pure traversal erases; a nested inductive, or one whose sort is excluded by `sortDecided`; an
`@[extern]` constructor under `extern := .preferAxiom`. Reference: the declarations Metalean's
loader declines (`Metalean/Checker/Slow/Loader.lean:129-139`), and the eraser's remapping of
`@[extern]` constructors. -/
def declExclusion (view : EnvView) (cfg : ErasureConfig) : ConstantInfo → Except EraseError Unit
  | .recInfo r => do
    let ivs := (r.all.flatMap (viewFind view)).filterMap fun | .inductInfo iv => some iv | _ => none
    let cvs := ((ivs.flatMap (·.ctors)).flatMap (viewFind view)).filterMap fun
      | .ctorInfo cv => some cv
      | _ => none
    if recStaysConstant cfg.nat r ivs cvs then
      throw (.outOfFragment s!"recursor {r.name}, which the eraser keeps as a constant")
    unless recShapeInFragment r ivs cvs || recShapeIdxInFragment r ivs cvs ||
        recShapeIdxIhInFragment r ivs cvs || (recShapeGenE r ivs cvs && noRecCtorE r ivs cvs) do
      throw (.outOfFragment s!"recursor {r.name}, eliminating only into Prop, or with an induction hypothesis that takes arguments or precedes a field")
  | .defnInfo d => do
    unless d.safety matches .safe do throw (.outOfFragment s!"unsafe or partial {d.name}")
    if (view.find? (Compiler.mkUnsafeRecName d.name)).isSome &&
        !((isStructuralRecursive (.defnInfo d) && cfg.structural == .kernel) ||
          (preDef? view cfg (.defnInfo d)).isSome) then
      throw (.outOfFragment s!"recursive definition {d.name}")
    if (view.implementedBy? d.name).isSome && !genCtorIdx view d then
      throw (.outOfFragment s!"{d.name} has an implemented_by target")
    unless d.all == [d.name] || mutualFix view cfg d do
      throw (.outOfFragment s!"mutual block {d.all}")
  | .opaqueInfo o => do
    if o.isUnsafe then throw (.outOfFragment s!"unsafe {o.name}")
    if (view.find? (Compiler.mkUnsafeRecName o.name)).isSome then
      throw (.outOfFragment s!"partial definition {o.name}")
    if (view.implementedBy? o.name).isSome then
      throw (.outOfFragment s!"{o.name} has an implemented_by target")
    unless o.all == [o.name] do throw (.outOfFragment s!"mutual block {o.all}")
  | .axiomInfo a => do
    if a.isUnsafe then throw (.outOfFragment s!"unsafe {a.name}")
    if (view.implementedBy? a.name).isSome then
      throw (.outOfFragment s!"{a.name} has an implemented_by target")
  | .thmInfo t => unless t.all == [t.name] do throw (.outOfFragment s!"mutual block {t.all}")
  | .quotInfo _ => pure ()
  | .inductInfo iv => do
    if iv.isUnsafe then throw (.outOfFragment s!"unsafe {iv.name}")
    if iv.numNested != 0 then throw (.outOfFragment s!"nested inductive {iv.name}")
    discard <| sortDecided iv
  | .ctorInfo cv => do
    if cv.isUnsafe then throw (.outOfFragment s!"unsafe {cv.name}")
    if cfg.extern == .preferAxiom && view.isExtern cv.name then
      throw (.outOfFragment s!"@[extern] constructor {cv.name}")

/-- The recursor is in one of the three shapes `recShapeInFragment`, `recShapeIdxInFragment` and
`recShapeIdxIhInFragment`. A recursor in the shape `recShapeGenE` of route 6 alone needs the condition
`route6ViewE` as well. -/
def oldShapesE (r : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) : Bool :=
  recShapeInFragment r ivs cvs || recShapeIdxInFragment r ivs cvs || recShapeIdxIhInFragment r ivs cvs

/-- Whether the definition `ci` is a canonical `casesOn` (`casesInfo?`), over the declarations the
recognizer reads, looked up through the view: `ci`, `T`, `T.rec`, the constructors of `T` and the
members of `T.rec`'s block; then `T`, `T.rec` and `T`'s constructors. Reference: none. -/
def recognizeCasesOn (view : EnvView) (ci : ConstantInfo) :
    Option (InductiveVal × RecursorVal × List ConstantInfo) :=
  match ci.name with
  | .str T "casesOn" =>
    match viewFind view T, viewFind view (mkRecName T) with
    | [.inductInfo I], [.recInfo R] =>
      let ctors := I.ctors.flatMap (viewFind view)
      let ds := ci :: .inductInfo I :: .recInfo R :: ctors ++ R.all.flatMap (viewFind view)
      (casesInfo? ds ci.name).map fun _ => (I, R, ctors)
    | _, _ => none
  | _ => none

/-- Drop the names of the work list that the closure has, and stop at one that is a recursor of
the closure that `declExclusion` excludes: the work list holds the constants of the read
expressions and the block members, constructors and inductives of the closure's declarations, so a
recursor there is read, and it may be in the closure as a companion (the `T.rec` of a recognized
`T.casesOn` or of an inductive `T` with one constructor), which `declExclusion` did not check.
Reference: none. -/
def dropKnown (view : EnvView) (cfg : ErasureConfig) (acc : List ConstantInfo) :
    List Name → Except EraseError (List Name)
  | [] => pure []
  | n :: todo => match findConst acc n with
    | some ci@(.recInfo _) => do declExclusion view cfg ci; dropKnown view cfg acc todo
    | some _ => dropKnown view cfg acc todo
    | none => pure (n :: todo)

/-- The definitions through which the type of a comparison of the kernel table refers to the proposition that it decides (the paths of
`Pipeline.Spec.decOps`). The semantics of the comparisons reads their kernel values. -/
def comparisonPath : List Name := [``instLTNat, ``Nat.lt, ``instLENat]

/-- A definition that is erased through a compiled body (`preDef?`). Its kernel value is read neither by the traversal nor by the evaluation, so the
two fragment tests can leave it out (`compiledReads`). A constant named `T.casesOn` is none, since the recognizer reads its
value, and the definitions of `comparisonPath` are none. -/
def compiledLeaf (view : EnvView) (cfg : ErasureConfig) : ConstantInfo → Bool
  | ci@(.defnInfo d) => (preDef? view cfg ci).isSome && !(d.name matches .str _ "casesOn") && !comparisonPath.contains d.name
  | _ => false

/-- The names that a `compiledLeaf` makes the closure read: the constants of its type and of its compiled body, and its block members. -/
def compiledReads (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : Except EraseError (List Name) := do
  declExclusion view cfg ci
  let ty ← exprConsts cfg ci.type
  let pre ← match preDef? view cfg ci with
    | some p => exprConsts cfg p
    | none => pure []
  return ty ++ pre ++ ci.all

/-- One declaration added to the closure: the names it makes the closure read, and the companion
recursor `T.rec` if it is a recognized `T.casesOn` or an inductive `T` with one constructor (the
oracle reads its universe parameters to type a projection of `T`). The read names: the constants
of its type; of its value if it is a definition that is not a recognized `casesOn`, and of its
compiled pre-definition (`preDef?`) if it has one, or an opaque (not of a theorem's value, which
the traversal erases as a proof); its block members
(`ConstantInfo.all`); the constructors of an inductive; the inductive of a constructor; the
recursors of the members of a recursor's block; for a
recognized `T.casesOn`, `T` (its value is not read; a constructor field that `visitAlt` substitutes
by an index, `substFields`, is an exclusion). Reference: the
dependencies `MR E/ErasureFunction.v:1602 erase_global_deps` follows. -/
def closureStepV (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) :
    Except EraseError (List Name × Option ConstantInfo) := do
  declExclusion view cfg ci
  let ty ← exprConsts cfg ci.type
  match ci with
  | .defnInfo d => match recognizeCasesOn view ci with
    | some (I, R, ctors) =>
      for c in ctors do
        if let .ctorInfo cv := c then
          unless (substFields I.type cv.numParams cv.type).all (·.isNone) do
            throw (.outOfFragment s!"{ci.name} on a constructor with an index field")
      pure (ty ++ I.name :: d.all, some (.recInfo R))
    | none =>
      let pre ← match preDef? view cfg ci with
        | some p => exprConsts cfg p
        | none => pure []
      return (ty ++ (← exprConsts cfg d.value) ++ pre ++ d.all, none)
  | .thmInfo t => pure (ty ++ t.all, none)
  | .opaqueInfo o => return (ty ++ (← exprConsts cfg o.value) ++ o.all, none)
  | .inductInfo iv => pure (ty ++ iv.all ++ iv.ctors, match iv.ctors, viewFind view (mkRecName iv.name) with
    | [_], [r@(.recInfo _)] => some r
    | _, _ => none)
  | .ctorInfo cv => pure (ty ++ [cv.induct], none)
  | .recInfo r => pure (ty ++ (r.all.map mkRecName).filter (· != r.name), none)
  | _ => pure (ty, none)

/-- `closureStepV`, or, with `skip`, a step that does not read the kernel value of a definition with a compiled body
(`compiledLeaf`): neither the traversal nor the evaluation reads it. Reference: none. -/
def closureStep (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) (skip : Bool := false) :
    Except EraseError (List Name × Option ConstantInfo) :=
  if skip && compiledLeaf view cfg ci then return (← compiledReads view cfg ci, none) else closureStepV view cfg ci

/-- The recursors of the other members of the block of a companion recursor that the fragment
test would accept: the closure reads them, so that the closure holds, with a recursor of a block
that may head a spine, the recursors of the block's members. -/
def companionSiblings (view : EnvView) (cfg : ErasureConfig) : ConstantInfo → List Name
  | ci@(.recInfo r) => match declExclusion view cfg ci with
    | .ok () => (r.all.map mkRecName).filter (· != r.name)
    | .error _ => []
  | _ => []

/-- Depth-first closure. `fuel` bounds the number of declarations added; names already in the
closure are dropped without fuel (`dropKnown`). The first exclusion stops the scan. A view that
answers `find? n` with a declaration of another name is rejected (a real `Environment` never does).
The second component lists the recognized `casesOn` of the closure (the definitions with a
companion). Reference:
`MR E/ErasureFunction.v:1602 erase_global_deps` (keeps what the term uses). With `skip` the closure
does not read the kernel values of definitions with a compiled body (`closureStep`). -/
def closure (view : EnvView) (cfg : ErasureConfig) : Nat → List Name → List ConstantInfo →
    List Name → (skip : Bool := false) → Except EraseError (List ConstantInfo × List Name)
  | 0, todo, acc, cases, _ => do
    match ← dropKnown view cfg acc todo with
    | [] => pure (acc, cases)
    | _ => throw (.fuel "collectDeps")
  | f+1, todo, acc, cases, skip => do
    match ← dropKnown view cfg acc todo with
    | [] => pure (acc, cases)
    | n :: todo => match view.find? n with
      | none => throw (.outOfFragment s!"unknown constant {n}")
      | some ci =>
        if ci.name != n then throw (.failed "view returned a declaration of another name")
        match ← closureStep view cfg ci skip with
        | (ns, none) => closure view cfg f (ns ++ todo) (ci :: acc) cases skip
        | (ns, some r) =>
          let cases := if ci matches .defnInfo _ then n :: cases else cases
          if (findConst acc r.name).isSome then
            closure view cfg f (ns ++ todo) (ci :: acc) cases skip
          else
            closure view cfg f (ns ++ (← exprConsts cfg r.type) ++ companionSiblings view cfg r ++ todo)
              (r :: ci :: acc) cases skip

/-- An inductive of the closure whose sort may be both zero and not zero, and whose fields the
traversal may read: its `casesOn` is recognized or it has one constructor (so it may be projected),
and some constructor has a field. Without fields there is nothing to decide: `PUnit`. Reference: none. -/
def eliminatedUndecided (decls : List ConstantInfo) (cases : List Name) : Option Name :=
  decls.findSome? fun
    | .inductInfo iv =>
      let elim := (cases.contains (.str iv.name "casesOn") || iv.ctors.length == 1) &&
        iv.ctors.any fun c => match findConst decls c with
          | some (.ctorInfo cv) => decide (0 < cv.numFields)
          | _ => false
      if elim && sortDecided iv matches .ok false then some iv.name else none
    | _ => none

/-- Two λ□ global declarations of the closure with one kername that `findCollision` does not see:
an inductive block and another block with different members and the same block name
(`mutualBlockKername`), or an inductive block whose name is the kername of a definition, theorem,
opaque or axiom of the closure (an inductive's own name, constructors and recursor are not λ□
declarations). Reference: none. -/
def findBlockCollision (decls : List ConstantInfo) : Option (Name × Name) :=
  let blocks := decls.filterMap fun | .inductInfo iv => some iv | _ => none
  blocks.findSome? fun iv₁ =>
    let k := mutualBlockKername iv₁.all
    match blocks.find? fun iv₂ => mutualBlockKername iv₂.all == k && iv₂.all != iv₁.all with
    | some iv₂ => some (iv₁.name, iv₂.name)
    | none => (decls.find? fun ci => (ci matches .defnInfo _ | .thmInfo _ | .opaqueInfo _ |
        .axiomInfo _) && toKername ci.name == k).map fun ci => (iv₁.name, ci.name)

/-- The expression that the traversal erases for a declaration (`visitMutual`): the compiled pre-definition if there is one, else the
value of a definition or an opaque; none for a theorem, which is a proof, and for a recognized `casesOn`. Reference: none. -/
def erasedBody? (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (ci : ConstantInfo) : Option Expr :=
  if ci matches .thmInfo _ then none else
  if (casesInfo? decls ci.name).isSome then none else
  match preDef? view cfg ci with
  | some p => some p
  | none => ci.value? (allowOpaque := true)

/-- Route 6's condition (`route6ViewE`) at one recursor. Reference: none. -/
def route6RecE (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool) (view : EnvView)
    (decls : List ConstantInfo) (rv : RecursorVal) : Bool :=
  match recBlockE decls rv with
  | some (ivs, cvs) =>
    old rv ivs cvs || !(recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs) ||
      ctorSortFieldsE (decls ++ viewRecsE view decls) rv ivs cvs
  | none => true

/-- **Route 6's condition at the recursors that are erased**: every recursor of the closure satisfies `route6RecE`, or occurs neither in
the program `e` nor in an expression that the traversal erases for a declaration of the closure. A recursor may be in the closure for
the type oracle alone, as the companion of a `T.casesOn`. Reference: none. -/
def route6ReadE (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool) (view : EnvView) (cfg : ErasureConfig)
    (e : Expr) (decls : List ConstantInfo) : Bool :=
  decls.all fun
    | .recInfo rv => route6RecE old view decls rv ||
        !(nameOccurs rv.name e || decls.any fun ci => (erasedBody? view cfg decls ci).any (nameOccurs rv.name))
    | _ => true

/-- The fragment test: the program's closure as the pure traversal reads it, or the first
exclusion. The closure holds the constants of the term and, for each of its declarations, those
of its type; of its value if it is a definition that is not a recognized `casesOn` (`casesInfo?`),
and of its compiled pre-definition (`preDef?`) if it has one, or an opaque (not of theorems); its
block members; the constructors of an inductive; the inductive
of a constructor; the structure of a projection; `Nat` for a Nat literal; for a recognized `T.casesOn`, `T` and `T.rec` (the
recognizer reads them; the value is not read, the recursor is not an exclusion); for an inductive
`T` with one constructor, `T.rec` (the oracle reads it to type a projection; not an exclusion).
`outOfFragment` exactly when the closure contains (`exprConsts`, `declExclusion`, `dropKnown`,
`closureStep`, `eliminatedUndecided`, `route6ReadE`): a recursor that a read expression or block names and that
the traversal keeps as a constant (`recStaysConstant`: a nested block, `Nat` or `Int` under
`nat := .machine`, an inductive whose sort may be `Prop` with a constructor field that is an index
of the constructor's type) or whose shape none of `recShapeInFragment`, `recShapeIdxInFragment`,
`recShapeIdxIhInFragment`, and `recShapeGenE` with `noRecCtorE`, admits; a closure that fails the
condition `route6ReadE` on the recursors admitted by `recShapeGenE` alone; a string literal; an
`unsafe`/`partial` constant, or one with an `_unsafe_rec` companion (except a definition whose
value mentions a `brecOn` (`isStructuralRecursive`) under `structural := .kernel`, and one that
has a compiled pre-definition, `preDef?`) or an `implemented_by` target (except that of a generated
`T.ctorIdx`, `genCtorIdx`); a
definition, theorem or opaque of a mutual block (except a definition of a block
whose members all have compiled pre-definitions, `mutualFix`); a nested or unsafe inductive; an `@[extern]` constructor under `extern := .preferAxiom`; under
`nat := .machine` a Nat literal, `Nat.zero`, `Nat.succ`, `Int.ofNat`, `Int.negSucc`, `Nat.casesOn`
or `Int.casesOn`; a recognized `casesOn` on an inductive with a constructor field that is an index
of the constructor's type (`indexFields`: `Acc`); an inductive whose type is not syntactically an
arity `Π x₁…xₙ, Sort u` (`arityShape`, `sortDecided`); an inductive whose sort may be both zero and not
zero that is cased on or has one constructor, and that has a field; an inductive whose sort is zero under
every assignment but not written `Prop`; under `remove_irrel_constr_args`, any inductive type; a
free variable, a metavariable or a level metavariable; or a constant the view does not have.
The scan completes before the collision check, so `outOfFragment` takes precedence over
`nameCollision`, which is reported when two closure constants have one kername (`findCollision`)
or two λ□ declarations would (`findBlockCollision`). Reference: the environment `Σ'` that
`MR E/ErasureFunction.v:1602 erase_global_deps` keeps, computed on the source side. -/
def collectDepsWith (skip : Bool) (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    Except EraseError (List ConstantInfo) := do
  let (decls, cases) ← closure view cfg collectFuel (← exprConsts cfg e) [] [] skip
  if let some n := eliminatedUndecided decls cases then
    throw (.outOfFragment s!"cases or projection on {n}, whose sort may be Prop or not")
  if cfg.remove_irrel_constr_args then
    if let some (.inductInfo iv) := decls.find? (· matches .inductInfo _) then
      throw (.outOfFragment s!"inductive {iv.name} under remove_irrel_constr_args")
  unless route6ReadE oldShapesE view cfg e decls do
    throw (.outOfFragment "a recursor of route 6's shape with a field outside the inhabited class")
  match findCollision decls with
  | some (a, b) => throw (.nameCollision a b)
  | none => match findBlockCollision decls with
    | some (a, b) => throw (.nameCollision a b)
    | none => pure decls

/-- **The fragment test**: `collectDepsWith` over the closure with all kernel values, and, if that is outside the fragment, over the
closure without the kernel values of the definitions that are erased through a compiled body. The traversal does not read these values,
so they are no reason to refuse a program; but the type oracle can unfold them, so the closure has them if the fragment
admits them. An error is that of the first test. Reference: `collectDepsWith`. -/
def collectDeps (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    Except EraseError (List ConstantInfo) :=
  match collectDepsWith false view cfg e with
  | .error (.outOfFragment w) => match collectDepsWith true view cfg e with
    | .ok decls => .ok decls
    | .error _ => .error (.outOfFragment w)
  | r => r

/-- A declaration the traversal emits as an axiom without reading its value: a definition alone
in its block, tagged `@[extern]`, under `extern := .preferAxiom` (`visitMutual`), that is not a
recognized `casesOn`. The fragment test for `nat := .machine` uses it. -/
def externLeaf (view : EnvView) (cfg : ErasureConfig) : ConstantInfo → Bool
  | ci@(.defnInfo d) => cfg.extern == .preferAxiom && view.isExtern d.name && d.all == [d.name] &&
      (recognizeCasesOn view ci).isNone
  | _ => false

/-- A `compiledLeaf` whose kernel value is a recursor, such as the functions that the driver makes for recursors (`RecBody.lean`). -/
def recursorLeaf (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : Bool :=
  compiledLeaf view cfg ci && match ci with
    | .defnInfo d => match d.value with
      | .const R _ => (view.find? R matches some (.recInfo _))
      | _ => false
    | _ => false

/-- `closure` for the `.machine` fragment test: an `externLeaf` contributes the constants of its
type only, and is not subject to `declExclusion` (its value, which may be a well-founded or an
`implemented_by` definition such as Lean's `Nat.gcd`, is not erased).

The kernel value of a `compiledLeaf` is not erased, but the type oracle unfolds it: the type of a term can be a function by recursion at a constructor
(`Pure.whnf`). So the closure holds what this value needs, if all of that is in the fragment (`strict`: with every kernel value read), and leaves the
value out otherwise. A program whose closure with all kernel values is in the fragment has that closure.

A `recursorLeaf` is read without its value in either case. The value names the recursor only, which need not have a shape of `declExclusion`, and
which the closure has nevertheless: the compiled body is a case distinction, and a `T.casesOn` brings `T.rec` along (`closureStep`). So the oracle
computes with a function that recurs on any inductive type. -/
def closureM (view : EnvView) (cfg : ErasureConfig) : Nat → (strict : Bool) → List Name → List ConstantInfo →
    List Name → Except EraseError (List ConstantInfo × List Name)
  | 0, _, todo, acc, cases => do
    match ← dropKnown view cfg acc todo with
    | [] => pure (acc, cases)
    | _ => throw (.fuel "collectDepsMachine")
  | f+1, strict, todo, acc, cases => do
    match ← dropKnown view cfg acc todo with
    | [] => pure (acc, cases)
    | n :: todo => match view.find? n with
      | none => throw (.outOfFragment s!"unknown constant {n}")
      | some ci =>
        if ci.name != n then throw (.failed "view returned a declaration of another name")
        if externLeaf view cfg ci then
          closureM view cfg f strict ((← exprConsts cfg ci.type) ++ todo) (ci :: acc) cases
        else if recursorLeaf view cfg ci then
          closureM view cfg f strict ((← compiledReads view cfg ci) ++ todo) (ci :: acc) cases
        else if !strict && compiledLeaf view cfg ci then
          match closureM view cfg f true [n] acc cases with
          | .ok (acc, cases) => closureM view cfg f strict todo acc cases
          | .error _ => do closureM view cfg f strict ((← compiledReads view cfg ci) ++ todo) (ci :: acc) cases
        else
        match ← closureStep view cfg ci with
        | (ns, none) => closureM view cfg f strict (ns ++ todo) (ci :: acc) cases
        | (ns, some r) =>
          let cases := if ci matches .defnInfo _ then n :: cases else cases
          if (findConst acc r.name).isSome then
            closureM view cfg f strict (ns ++ todo) (ci :: acc) cases
          else
            closureM view cfg f strict (ns ++ (← exprConsts cfg r.type) ++ companionSiblings view cfg r ++ todo)
              (r :: ci :: acc) cases

/-- The constants the eraser adds under `nat := .machine`: `Nat.add` and
`Nat.shiftLeft` (a literal above `machineMaxLiteral`, `natLimbSplit`; `Nat.succ`), `Nat.beq`,
`Nat.sub` and `Bool` (`Nat.casesOn`, and the body of `Nat.rec`, `natRecMachineBody`). -/
def natMachineDeps : List Name := [``Nat.add, ``Nat.shiftLeft, ``Nat.beq, ``Nat.sub, ``Bool]

/-- The fragment test of `nat := .machine`: the closure of `collectDeps` computed
under `nat := .peano`, which admits Nat literals, `Nat.zero`, `Nat.succ`, `Nat.casesOn` and
`Nat.rec`, with the constants of `natMachineDeps` added to the roots and the `@[extern]` operations as leaves
(`closureM`, `externLeaf`); `Int.ofNat`, `Int.negSucc`
and `Int.casesOn` stay outside unless `ErasureConfig.intCtors` is set. The condition `route6ReadE` of `collectDeps` on the
types of constructor fields is not asked here: the theorems of this route ask it of the recursors that a term
names (`constQWB`, `proof/EraseProof/Machine/Iface11/FragW.lean`). Only
under `nat := .machine`. `#erase` does not route by it: it is the hypothesis of the `.machine`
correctness theorems (`proof/Asm/Nat/MachineSpec.lean`) and of the `.machine` corpus run
(`test/boundary/machine-corpus.sh`), which erase by `erasePure` over its closure. Reference:
none. -/
def collectDepsMachine (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    Except EraseError (List ConstantInfo) := do
  unless cfg.nat.isMachine do throw (.outOfFragment "collectDepsMachine: nat is not .machine")
  let cfgP := { cfg with nat := .peano }
  let cs ← exprConsts cfgP e
  if let some c := cs.find? (!cfg.intCtors && [``Int.ofNat, ``Int.negSucc, ``Int.casesOn].contains ·) then
    throw (.outOfFragment s!"{c} under nat := .machine")
  let (decls, cases) ← closureM view cfgP collectFuel false (cs ++ natMachineDeps) [] []
  if let some n := eliminatedUndecided decls cases then
    throw (.outOfFragment s!"cases or projection on {n}, whose sort may be Prop or not")
  if cfg.remove_irrel_constr_args then
    if let some (.inductInfo iv) := decls.find? (· matches .inductInfo _) then
      throw (.outOfFragment s!"inductive {iv.name} under remove_irrel_constr_args")
  match findCollision decls with
  | some (a, b) => throw (.nameCollision a b)
  | none => match findBlockCollision decls with
    | some (a, b) => throw (.nameCollision a b)
    | none => pure decls

/-- Where `#erase` sends an input. Reference: none. -/
inductive Route where
  | viaPure (r : Except EraseError (Program × List Kername))
  | viaMeta

/-- The routing decision: in-fragment programs take the pure path; `outOfFragment` goes to
the unchanged `Meta` path; every other `collectDeps` error is an error of `#erase`. Reference:
none. -/
def route (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Route :=
  match collectDeps view cfg e with
  | .ok decls => .viaPure (erasePure view cfg decls e)
  | .error (.outOfFragment _) => .viaMeta
  | .error err => .viaPure (.error err)

/-- The text of an error of the pure path in the message of `#erase`. Reference: none. -/
def EraseError.describe : EraseError → String
  | .outOfFragment w => s!"outside the fragment: {w}"
  | .nameCollision a b => s!"the constants {a} and {b} have the same kername"
  | .fuel site => s!"out of fuel in {site}"
  | .failed msg => msg

/-- A kername that two global declarations of the list have, if any (`seen`: the kernames before
the list). Reference: none (`toKername` and `mutualBlockKername` are not injective). -/
def dupKername (ds : GlobalDeclarations) (seen : Std.HashSet Kername := {}) : Option Kername :=
  match ds with
  | [] => none
  | (k, _) :: ds => if seen.contains k then some k else dupKername ds (seen.insert k)

/-- The `#erase` entry point. On the `Meta` path, a program with two global declarations of one
kername is an error (on the pure path, `collectDeps` reports it). Reference: the erasure run of
`MR E/ErasureFunctionProperties.v:657 erase_correct`
(`erase … = t'`, `erase_global_deps … = Σ'`). -/
def eraseEntry (view : EnvView) (cfg : ErasureConfig) (e : Expr) :
    CoreM (Program × List Kername) :=
  match route view cfg e with
  | .viaPure (.ok r) => pure r
  | .viaPure (.error err) => throwError "erasure failed: {err.describe}"
  | .viaMeta => do
    let r@(.untyped ds _, _) ← erase e cfg
    if let some k := dupKername ds then
      throwError "erasure failed: two declarations of the program have the kername {Serialize.to_sexpr k}"
    pure r

end Erasure
