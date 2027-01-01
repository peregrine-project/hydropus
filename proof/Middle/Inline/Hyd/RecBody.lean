import Middle.FrontProg.EqDef

/-!
# A recursor as a recursive function

The code of a recursor `T.rec` is that of a recursive function: a case distinction on the major premise, where the branch of a constructor is what
the reduction rule of the recursor says, and the recursors in it are the recursive calls. `recDefs` makes this function for every recursor of the
block of `T.rec`, by one rule:

* `T.rec._hydropus_rec` is a definition with the type of `T.rec` and the value `T.rec`, so it is equal to the recursor by definition;
* its compiled body (`Erasure.preDef?`) is `fun params motives minors indices major => J.casesOn … major branches`, where `J` is the inductive type of the
  major premise, and the branch of a constructor is the right-hand side of the rule of `T.rec` for it, applied to the parameters, the motives and the
  minor premises.

The rule does not look at the shape of the recursor: it reads the reduction rules that Lean's kernel uses. So the places of the induction hypotheses, their
arguments, the indices, the number of motives, and the auxiliary types of a nested block (`J` is then a container, such as `List`) are no cases of it. A
recursor that is used as a value or with too few arguments is a function with a body that is used so, as every other one (`RCBDriver.etaUses`).

A recursor that eliminates into `Prop` only is a proof when it has all its arguments. Its definition is a theorem here.

A block without induction hypotheses is no recursion: the value of the definition is the case distinction itself. So is a use of a recursor that ignores its
hypotheses (`asCases`).

Nothing here is trusted: the typed environment checks the bodies of the program that the theorem is about, and Lean's kernel each value in which a
recursor is replaced (`RCBDriver.checkVal`).

Counterpart: none (MetaRocq has `match` and `fix`, and its recursors are such functions).
-/

open Lean Meta Erasure

namespace Middle.Inline.Hyd.RecBody

/-- The name of the function for a recursor. -/
def fnName (r : Name) : Name := r.str "_hydropus_rec"

/-- The recursors of the block of `r`: those of the types that are declared together, then those of the containers of a nested block. -/
def blockRecs (r : RecursorVal) : List Name :=
  r.all.map mkRecName ++
    (List.range (r.numMotives - r.all.length)).map fun i => .str (r.all.headD .anonymous) s!"rec_{i + 1}"

/-- The recursor eliminates into `Prop` only: it has no universe parameter more than its inductive type. -/
def propOnly (env : Environment) (r : RecursorVal) : Bool :=
  match env.find? (r.all.headD .anonymous) with
  | some (.inductInfo iv) => r.levelParams.length == iv.levelParams.length
  | _ => false

/-- The case distinction for the recursor `r`, with the recursors of the block renamed by `ren` in the branches. -/
def body (r : RecursorVal) (ren : Name → Name) : MetaM Expr :=
  forallBoundedTelescope r.type (some (r.getMajorIdx + 1)) fun xs res => do
    unless xs.size == r.getMajorIdx + 1 do throwError "{r.name}: a type with fewer arguments than the recursor has"
    let major := xs.back!
    let ty ← inferType major
    let .const J ls := ty.getAppFn | throwError "{r.name}: the major premise has no inductive type"
    let .inductInfo iv ← getConstInfo J | throwError "{r.name}: the major premise has no inductive type"
    let cases ← getConstInfo (mkCasesOnName J)
    let args := ty.getAppArgs
    let indices := args.extract iv.numParams args.size
    let toProp := propOnly (← getEnv) r
    let casesToProp := cases.levelParams.length == iv.levelParams.length
    -- such a pair needs a type that is declared with `bootstrap.inductiveCheckResultingUniverse false`
    if casesToProp && !toProp then throwError "{r.name}: {cases.name} eliminates into Prop only, and the recursor does not"
    let elim := if casesToProp then [] else if toProp then [levelZero] else (r.levelParams.take 1).map Level.param
    let shared := xs.extract 0 r.getFirstIndexIdx
    let branches := r.rules.toArray.map fun rule => (rule.rhs.beta shared).replace fun
      | .const c us => if ren c == c then none else some (.const (ren c) us)
      | _ => none
    let motive ← mkLambdaFVars (indices.push major) res
    mkLambdaFVars xs (mkAppN (.const cases.name (elim ++ ls)) (args.extract 0 iv.numParams ++ #[motive] ++ indices ++ #[major] ++ branches))

/-- **The functions of the block of the recursor `r`.** They are declarations of the environment afterwards. The result has the slots of the compiled bodies,
none for a block that eliminates into `Prop` only or that has no induction hypotheses. -/
def recDefs (r : RecursorVal) : MetaM (List DefinitionVal) := do
  let env ← getEnv
  let block := blockRecs r
  let ren (slot : Bool) (c : Name) : Name :=
    if block.contains c then (if slot then Compiler.mkUnsafeRecName (fnName c) else fnName c) else c
  let rs ← block.mapM fun c => do
    let .recInfo r ← getConstInfo c | throwError "{c} is no recursor"
    pure r
  -- a recursion, or a case distinction
  let calls := rs.any fun r => r.rules.any fun rule => rule.rhs.getUsedConstants.any block.contains
  let mut slots := []
  for r in rs do
    let n := fnName r.name
    let addDecl (d : Declaration) : MetaM Unit := unless env.contains n do Lean.addDecl d
    let rec_ : Expr := .const r.name (r.levelParams.map .param)
    if propOnly env r then
      addDecl <| .thmDecl { name := n, levelParams := r.levelParams, type := r.type, value := rec_ }
    else if calls then
      addDecl <| .defnDecl { name := n, levelParams := r.levelParams, type := r.type, value := rec_, hints := .abbrev, safety := .safe,
                             all := block.map fnName }
      slots := { name := Compiler.mkUnsafeRecName n, levelParams := r.levelParams, type := r.type, value := ← body r (ren true)
                 hints := .opaque, safety := .partial, all := block.map (ren true) } :: slots
    else
      addDecl <| .defnDecl { name := n, levelParams := r.levelParams, type := r.type, value := ← body r id, hints := .abbrev, safety := .safe }
  return slots

/-- The minor premise `fun fields hypotheses => b` as `fun fields => b`, if it has all these binders and `b` uses none of the `hyps` hypotheses. -/
def withoutHyps : (fields hyps : Nat) → Expr → Option Expr
  | 0, hyps, m => do
    let rec strip : Nat → Expr → Option Expr
      | 0, b => some b
      | k + 1, .lam _ _ b _ => strip k b
      | _, _ => none
    let b ← strip hyps m
    if (List.range hyps).any b.hasLooseBVar then none else some (b.lowerLooseBVars hyps hyps)
  | k + 1, hyps, .lam x t b i => (withoutHyps k hyps b).map (.lam x t · i)
  | _, _, _ => none

/-- The body of a term under `n` binders `fun`. -/
def underLams : Nat → Expr → Expr
  | n + 1, .lam _ _ b _ => underLams n b
  | _, e => e

/-- **A use of a recursor that ignores its induction hypotheses is a case distinction**: `T.rec p C m₁ … i x` with `mⱼ = fun fields hypotheses => bⱼ` and no
hypothesis in `bⱼ` is `T.casesOn p C i x (fun fields => b₁) …`. Lean's `f._sparseCasesOn_i`, of a match with a wildcard, is such a use. `args` are the arguments of
the use, at least up to the major premise. Only for one motive: the `T.casesOn` of a block has other motives than the use, and is not equal by definition. -/
def asCases (find? : Name → Option ConstantInfo) (r : RecursorVal) (us : List Level) (args : Array Expr) : Option Expr := do
  if r.numMotives != 1 || args.size ≤ r.getMajorIdx then none else
  let T ← r.all.head?
  let cases ← find? (mkCasesOnName T)
  if cases.levelParams.length != r.levelParams.length then none else
  let minors ← (r.rules.zipIdx).mapM fun (rule, j) => do
    let binders := r.numParams + r.numMotives + r.numMinors + rule.nfields
    -- the right side of the rule is `fun … => mⱼ fields hypotheses`
    let hyps := (underLams binders rule.rhs).getAppNumArgs - rule.nfields
    withoutHyps rule.nfields hyps (← args[r.getFirstMinorIdx + j]?)
  return mkAppN (.const cases.name us) (args.extract 0 r.getFirstMinorIdx ++ args.extract r.getFirstIndexIdx (r.getMajorIdx + 1) ++ minors.toArray ++
    args.extract (r.getMajorIdx + 1) args.size)

/-- `e` with the function for each recursor of `rs`, or with a case distinction where a use ignores its induction hypotheses (`asCases`). -/
partial def replaceRecs (find? : Name → Option ConstantInfo) (rs : NameSet) (e : Expr) : Expr :=
  if rs.isEmpty then e else e.replace fun e => match e with
    | .const c us => if rs.contains c then some (.const (fnName c) us) else none
    | .app .. => match e.getAppFn with
      | .const c us => if !rs.contains c then none else match find? c with
        | some (.recInfo r) => (asCases find? r us e.getAppArgs).map fun e' =>
          mkAppN e'.getAppFn (e'.getAppArgs.map (replaceRecs find? rs))
        | _ => none
      | _ => none
    | _ => none

/-- The recursors that `e` names. -/
def recsOf (find? : Name → Option ConstantInfo) (e : Expr) : List RecursorVal :=
  e.getUsedConstants.toList.filterMap fun c => match find? c with
    | some (.recInfo r) => some r
    | _ => none

/-- The eraser translates the recursor `r` itself, to a λ□ fixpoint at each use with a literal telescope (`Erasure.oldShapesE`). For such a recursor the
function is not needed. -/
def native (view : EnvView) (r : RecursorVal) : Bool :=
  let ivs := (r.all.flatMap (viewFind view)).filterMap fun | .inductInfo iv => some iv | _ => none
  let cvs := ((ivs.flatMap (·.ctors)).flatMap (viewFind view)).filterMap fun | .ctorInfo cv => some cv | _ => none
  !recStaysConstant .peano r ivs cvs && oldShapesE r ivs cvs

/-- The function for the recursor `r` is in the fragment: its block has no auxiliary types, and no constructor has a field that is an index (as `Acc` has).
In a value that is not compiled, only such a recursor becomes a function. -/
def fits (view : EnvView) (r : RecursorVal) : Bool :=
  r.numMotives == r.all.length && r.all.all fun T => match view.find? T with
    | some (.inductInfo iv) => iv.ctors.all fun c => match view.find? c with
      | some (.ctorInfo cv) => (substFields iv.type cv.numParams cv.type).all (·.isNone)
      | _ => false
    | _ => false

/-- Which recursors become functions, and in which values. -/
structure Sub where
  values : NameSet := {}
  recs : NameSet := {}

/-- The values, of definitions and of the slots of compiled bodies, that the fragment test reads from the names `todo` on (`Erasure.closureM`). The
kernel value of a function with a compiled body, which only the type oracle unfolds, is among them with `kernel := true`, unless it is a recursor
(`Erasure.recursorLeaf`). -/
partial def readValues (view : EnvView) (todo : List Name) (seen vals : NameSet) (kernel : Bool := false) : NameSet :=
  let readValues (view : EnvView) (todo : List Name) (seen vals : NameSet) := readValues view todo seen vals kernel
  match todo with
  | [] => vals
  | c :: todo =>
    if seen.contains c then readValues view todo seen vals else
    let seen := seen.insert c
    let consts (e : Expr) : List Name := e.getUsedConstants.toList.map fun m => (Compiler.isUnsafeRecName? m).getD m
    match view.find? c with
    | none => readValues view todo seen vals
    | some ci =>
      let ty := consts ci.type
      match ci with
      | .defnInfo d =>
        let isCases := match c with
          | .str T "casesOn" => (match view.find? T with
            | some (.inductInfo _) => true
            | _ => false)
          | _ => false
        if view.isExtern c then readValues view (ty ++ todo) seen vals
        else if isCases then readValues view (c.getPrefix :: ty ++ todo) seen vals
        else
          let u := Compiler.mkUnsafeRecName c
          match view.find? u with
          | some (.defnInfo b) =>
            let isRec := match d.value with
              | .const R _ => (view.find? R matches some (.recInfo _))
              | _ => false
            if kernel && !isRec then readValues view (ty ++ consts b.value ++ consts d.value ++ d.all ++ todo) seen ((vals.insert u).insert c)
            else readValues view (ty ++ consts b.value ++ d.all ++ todo) seen (vals.insert u)
          | _ => readValues view (ty ++ consts d.value ++ todo) seen (vals.insert c)
      | .inductInfo i => readValues view (ty ++ i.ctors ++ i.all ++ todo) seen vals
      | .ctorInfo cv => readValues view (cv.induct :: ty ++ todo) seen vals
      | .opaqueInfo o => readValues view (ty ++ consts o.value ++ todo) seen vals
      | _ => readValues view (ty ++ todo) seen vals

/-- `#rec_body r₁ r₂ …`: the bodies for the recursors, checked for their type with the recursors in place of the functions. -/
elab "#rec_body " rs:ident* : command => Elab.Command.liftTermElabM do
  for r in rs do
    let .recInfo r ← getConstInfo (← realizeGlobalConstNoOverload r) | throwError "no recursor"
    let b ← body r id
    unless ← isDefEq (← inferType b) r.type do throwError "{r.name}: the body has another type"
    Meta.check b
    logInfo m!"{r.name}: {b}"

end Middle.Inline.Hyd.RecBody
