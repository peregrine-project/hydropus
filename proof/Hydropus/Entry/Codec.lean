import Hydropus.Entry.Types
import Hydropus.Entry.Val

/-!
# The conversions between a first-order type and its trees

Both are made from the declaration of the type: one definition for each inductive type, by recursion where the type is recursive. Lean's elaborator
finds the recursion and its kernel checks the definitions with the program, as if the user had written them.

* `encOf A x`: the tree of `x : A`. A constructor becomes its number and the trees of its fields. Proofs and types are left out.
* `decOf A v`: the value `Option A` of a tree `v`, for the types of arguments. It is `none` at a tree that is none of a value of `A`. **A proof in a constructor is
  decided** when the argument is read, so the argument of the type `Fin 5` cannot be 7.
* `programOf f`: the term that is compiled for the program `f`.

An argument has conditions that a result does not have (`ArgReason`): something outside the program makes it.
-/

open Lean Meta Elab

namespace Hydropus.Entry

/-- Why a first-order type cannot be the type of an argument. -/
inductive ArgReason where
  /-- A constructor has a proof, and there is no instance of `Decidable` for the proposition. -/
  | undecided (c : Name) (p : MessageData)
  /-- A constructor has a type as a field. -/
  | typeField (c : Name) (n : Name)
  /-- An indexed family. -/
  | indexed (ty : MessageData)

/-- The text of a reason. -/
def ArgReason.text : ArgReason → MessageData
  | .undecided c p => m!"the constructor `{c}` has a proof of{indentD p}\nand Lean finds no instance of `Decidable` for it, so an argument cannot be checked"
  | .typeField c n => m!"the constructor `{c}` has a type as its field `{n}`, and a type is no data"
  | .indexed ty => m!"it contains the inductive family{indentD ty}\nwith an index, and an argument has no proof that its index is right"

/-- The definitions made so far: the inductive type at its parameters, as a function of the variables in it, and the name of the conversion. -/
structure Defs where
  encs : Array (Lean.Expr × Name) := #[]
  decs : Array (Lean.Expr × Name) := #[]
  /-- The conversions from trees whose definitions are being made, and the bound for a call of one of them. -/
  bound : Option (Array Name × Lean.Expr) := none
  /-- The conversions from trees, block by block, and whether they take a bound. A block comes after those that it uses. -/
  blocks : Array (Bool × Array (Lean.Expr × Name)) := #[]

/-- The generator. The error is the reason why a type is refused for an argument. -/
abbrev GenM := ExceptT ArgReason (StateRefT Defs TermElabM)

private def refuseArg {α : Type} (r : ArgReason) : GenM α := ExceptT.mk (pure (.error r))

private def withLocal {α : Type} (n : Name) (d : Lean.Expr) (k : Lean.Expr → GenM α) : GenM α :=
  ExceptT.mk (withLocalDeclD n d fun x => (k x).run)

private def withFields {α : Type} (ty : Lean.Expr) (n : Nat) (k : Array Lean.Expr → Lean.Expr → GenM α) : GenM α :=
  ExceptT.mk (forallBoundedTelescope ty n fun xs r => (k xs r).run)

private def val : Lean.Expr := mkConst ``Val
private def vnil : Lean.Expr := mkConst ``Val.nil

/-- An inductive type at its arguments. -/
structure Ind where
  info : InductiveVal
  us : List Level
  params : Array Lean.Expr
  indices : Array Lean.Expr

/-- The inductive type that `ty` is, or `none` for `Nat`. -/
private def indOf (ty : Lean.Expr) : MetaM (Option Ind) := do
  let .const n us := ty.getAppFn | throwError "not an inductive type:{indentExpr ty}"
  if n == ``Nat then return none
  let .inductInfo info ← getConstInfo n | throwError "not an inductive type:{indentExpr ty}"
  let args := ty.getAppArgs
  return some { info, us, params := args.extract 0 info.numParams, indices := args.extract info.numParams args.size }

/-- The type without its indices. -/
private def Ind.family (i : Ind) : Lean.Expr := mkAppN (.const i.info.name i.us) i.params

/-- The values of the type may contain values of the same type. -/
private def Ind.recursive (i : Ind) : Bool := i.info.isRec || i.info.numNested > 0 || i.info.all.length > 1

/-- **The types that are defined together with this one**: those of its mutual block and the nested ones, such as `List Rose` for `Rose`. They are the types of the
motives of the recursor. -/
private def Ind.block (i : Ind) : MetaM (Array Lean.Expr) := do
  unless i.recursive do return Array.singleton i.family
  let r ← getConstInfoRec (mkRecName i.info.name)
  let us := if r.levelParams.length > i.us.length then List.cons Level.one i.us else i.us
  forallBoundedTelescope (← inferType (mkAppN (mkConst r.name us) i.params)) r.numMotives fun ms _ => ms.mapM fun m => do
    forallTelescope (← inferType m) fun xs _ => do
      let some j ← indOf (← whnf (← inferType xs.back!)) | throwError "a motive on `Nat`"
      return j.family

/-- The variables of a term, in the order of the context, with those in their types. -/
private partial def varsOf (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let rec go (todo : List Lean.Expr) (seen : FVarIdSet) : MetaM FVarIdSet := match todo with
    | .nil => return seen
    | .cons e todo => do
      let new := (collectFVars {} e).fvarIds.filter (!seen.contains ·)
      go ((← new.toList.mapM fun x => do instantiateMVars (← x.getType)) ++ todo) (new.foldl (·.insert ·) seen)
  let s ← go (List.cons e List.nil) {}
  return ((← getLCtx).foldl (init := #[]) fun xs d => if s.contains d.fvarId then xs.push d.toExpr else xs)

/-- The definition for a family among those made so far. -/
private def lookup (ds : Array (Lean.Expr × Name)) (key : Lean.Expr) : MetaM (Option Name) := do
  for (k, n) in ds do
    if ← isDefEq k key then return some n
  return none

/-- A field of which no value is kept. -/
private def erasedType (d : Lean.Expr) : MetaM Bool := isProp d <||> isTypeFormerType d

/-- A name that is neither declared nor planned: `hydropus.tree_1`, `hydropus.tree_2`, and so on. -/
private def freshName (s : String) : GenM Name := do
  let ds ← get
  let env ← getEnv
  let planned := (ds.encs ++ ds.decs).map (·.2)
  let mut i := 1
  while env.contains (.str `hydropus s!"{s}_{i}") || planned.contains (.str `hydropus s!"{s}_{i}") do i := i + 1
  return .str `hydropus s!"{s}_{i}"

/-- A definition of the generator. -/
private def preDef (n : Name) (type value : Lean.Expr) : TermElabM PreDefinition := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  return PreDefinition.mk (← getRef) DefKind.def List.nil {} n Syntax.missing 0 type value TerminationHints.none

/-- The type of the conversion for a family with the indices, and its value from the body at the arguments `is` and `x`. `enc` is its direction. -/
private def withArgs {α : Type} (i : Ind) (k : Array Lean.Expr → Lean.Expr → Lean.Expr → GenM α) : GenM α := do
  withFields (← inferType i.family) i.info.numIndices fun is _ => do
    let t := mkAppN i.family is
    withLocal `x t fun x => k is x t

/-! ## From a value to its tree -/

private def conOf (c : Nat) (fs : Array Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Val.con) (mkRawNatLit c) (fs.foldr (fun v vs => mkApp2 (mkConst ``Val.cons) v vs) vnil)

mutual
/-- **The tree of the value `x` of the type `ty`.** -/
partial def encOf (ty x : Lean.Expr) : GenM Lean.Expr := do
  let ty ← whnf ty
  let some i ← indOf ty | return .app (mkConst ``Val.num) x
  let xs ← varsOf i.family
  let key ← mkLambdaFVars xs i.family
  let n ← match ← lookup (← get).encs key with
    | some n => pure n
    | none => do
      encDefs (← i.block)
      let some n ← lookup (← get).encs key | throwError "no conversion for{indentExpr ty}"
      pure n
  return .app (mkAppN (mkAppN (mkConst n) xs) i.indices) x

/-- The definitions for the types of a block. -/
partial def encDefs (tys : Array Lean.Expr) : GenM Unit := do
  let ns ← tys.mapM fun T => do
    let n ← freshName "tree"
    let key ← mkLambdaFVars (← varsOf T) T
    modify fun s => { s with encs := s.encs.push (key, n) }
    return n
  let ps ← (tys.zip ns).mapM fun (T, n) => do
    let xs ← varsOf T
    let some i ← indOf (← whnfCore T) | throwError "not an inductive type:{indentExpr T}"
    withArgs i fun is x _ => do
      let us := List.cons Level.one i.us
      let motive ← withFields (← inferType i.family) i.info.numIndices fun js _ => withLocal `x (mkAppN i.family js) fun y => mkLambdaFVars (js.push y) val
      let kept (fs : Array Lean.Expr) : GenM (Array Lean.Expr) := fs.filterMapM fun f => do
        let d ← inferType f
        if ← erasedType d then return none else return some (← encOf d f)
      let cs ← i.info.ctors.mapM fun c => do
        let ci ← getConstInfoCtor c
        withFields (← inferType (mkAppN (mkConst c i.us) i.params)) ci.numFields fun fs _ => do
          let es ← kept fs
          return (es.isEmpty, ← mkLambdaFVars fs (conOf ci.cidx es))
      -- a type with one constructor and no data has one tree. (No `casesOn` is made for `Unit` then, which could be a proposition for the front.)
      let body := match cs with
        | .cons (true, _) .nil => conOf 0 #[]
        | _ => mkAppN (.app (mkAppN (.app (mkAppN (mkConst (mkCasesOnName i.info.name) us) i.params) motive) is) x) (cs.map (·.2)).toArray
      let args := (xs ++ is).push x
      preDef n (← mkForallFVars args val) (← mkLambdaFVars args body)
  addPreDefinitions (← getLCtx, ← getLocalInstances) ps
end

/-! ## From a tree to a value -/

private def levelOf (ty : Lean.Expr) : MetaM Level := do
  let .sort (.succ u) ← whnf (← inferType ty) | throwError "not a type of data:{indentExpr ty}"
  return u

private def noneOf (ty : Lean.Expr) : MetaM Lean.Expr := return .app (mkConst ``Option.none (List.cons (← levelOf ty) List.nil)) ty
private def someOf (ty x : Lean.Expr) : MetaM Lean.Expr := return mkApp2 (mkConst ``Option.some (List.cons (← levelOf ty) List.nil)) ty x
private def optionOf (ty : Lean.Expr) : MetaM Lean.Expr := return .app (mkConst ``Option (List.cons (← levelOf ty) List.nil)) ty

/-- `match o with | none => none | some x => k x` for `o : Option d`, with the result type `Option ty`. -/
private def bindOpt (ty d o : Lean.Expr) (n : Name) (k : Lean.Expr → GenM Lean.Expr) : GenM Lean.Expr := do
  let us := List.cons (mkLevelSucc (← levelOf ty)) (List.cons (← levelOf d) List.nil)
  let e := mkApp4 (mkConst ``Option.casesOn us) d (.lam `o (← optionOf d) (← optionOf ty) .default) o (← noneOf ty)
  return .app e (← withLocal n d fun x => do mkLambdaFVars (Array.singleton x) (← k x))

/-- `match v with | num n => num n | con c fs => con c fs | nil => nil | cons v vs => cons v vs` with the result type `Option ty`. -/
private def caseVal (ty v : Lean.Expr) (num : Lean.Expr → GenM Lean.Expr) (con : Lean.Expr → Lean.Expr → GenM Lean.Expr) (nil : GenM Lean.Expr)
    (cons : Lean.Expr → Lean.Expr → GenM Lean.Expr) : GenM Lean.Expr := do
  let e := mkApp2 (mkConst ``Val.casesOn (List.cons (mkLevelSucc (← levelOf ty)) List.nil)) (.lam `v val (← optionOf ty) .default) v
  let a ← withLocal `n (mkConst ``Nat) fun n => do mkLambdaFVars (Array.singleton n) (← num n)
  let b ← withLocal `c (mkConst ``Nat) fun c => withLocal `fs val fun fs => do mkLambdaFVars #[c, fs] (← con c fs)
  let d ← withLocal `v val fun v => withLocal `vs val fun vs => do mkLambdaFVars #[v, vs] (← cons v vs)
  return mkApp4 e a b (← nil) d

/-- The branch number `c` of a list, and `none` after its end. -/
private def dispatch (ty : Lean.Expr) : List Lean.Expr → Lean.Expr → GenM Lean.Expr
  | .nil, _ => do noneOf ty
  | .cons b bs, c => do
    let u := List.cons (mkLevelSucc (← levelOf ty)) List.nil
    let e := mkApp3 (mkConst ``Nat.casesOn u) (.lam `n (mkConst ``Nat) (← optionOf ty) .default) c b
    return .app e (← withLocal `c (mkConst ``Nat) fun c => do mkLambdaFVars (Array.singleton c) (← dispatch ty bs c))

mutual
/-- **The value of the type `ty` of the tree `v`**, or `none`. -/
partial def decOf (ty v : Lean.Expr) : GenM Lean.Expr := do
  let ty ← whnf ty
  let some i ← indOf ty |
    return ← caseVal ty v (fun n => do someOf ty n) (fun _ _ => do noneOf ty) (do noneOf ty) fun _ _ => do noneOf ty
  if i.info.numIndices > 0 then refuseArg (.indexed (← addMessageContext m!"{ty}"))
  let xs ← varsOf i.family
  let key ← mkLambdaFVars xs i.family
  let n ← match ← lookup (← get).decs key with
    | some n => pure n
    | none => do
      decDefs (← i.block)
      let some n ← lookup (← get).decs key | throwError "no conversion for{indentExpr ty}"
      pure n
  let f := mkAppN (mkConst n) xs
  unless i.recursive do return .app f v
  -- inside the definitions of the block, the bound is the one that is left
  match (← get).bound with
    | some (ns, k) => if ns.contains n then return mkApp2 f k v
    | none => pure ()
  return mkApp2 f (.app (mkConst ``Val.size) v) v

/-- The definitions for the types of a block. **A recursive type is read by recursion on a number**, with the size of the tree at the start, and not by recursion on the
tree: a constructor is two levels of the tree above its fields, and Lean's recursion over two levels keeps pairs of pairs, which the size analysis cannot tell apart. -/
partial def decDefs (tys : Array Lean.Expr) : GenM Unit := do
  let ns ← tys.mapM fun T => do
    let n ← freshName "value"
    let key ← mkLambdaFVars (← varsOf T) T
    modify fun s => { s with decs := s.decs.push (key, n) }
    return n
  let ps ← (tys.zip ns).mapM fun (T, n) => do
    let xs ← varsOf T
    let some i ← indOf (← whnfCore T) | throwError "not an inductive type:{indentExpr T}"
    if i.info.numIndices > 0 then refuseArg (.indexed (← addMessageContext m!"{T}"))
    let read (v : Lean.Expr) : GenM Lean.Expr := do
      caseVal T v (fun _ => do noneOf T) (con := fun c fs => do
          dispatch T (← i.info.ctors.mapM fun c => do
            let f := mkAppN (mkConst c i.us) i.params
            fieldsFrom T c f (← inferType f) fs) c)
        (do noneOf T) fun _ _ => do noneOf T
    withLocal `v val fun v => do
      unless i.recursive do
        let args := xs.push v
        return ← preDef n (← mkForallFVars args (← optionOf T)) (← mkLambdaFVars args (← read v))
      withLocal `k (mkConst ``Nat) fun k => do
        let u := List.cons (mkLevelSucc (← levelOf T)) List.nil
        let outer := (← get).bound
        let step ← withLocal `k (mkConst ``Nat) fun k => do
          modify fun s => { s with bound := some (ns, k) }
          mkLambdaFVars (Array.singleton k) (← read v)
        modify fun s => { s with bound := outer }
        let body := mkApp4 (mkConst ``Nat.casesOn u) (.lam `n (mkConst ``Nat) (← optionOf T) .default) k (← noneOf T) step
        let args := (xs.push k).push v
        preDef n (← mkForallFVars args (← optionOf T)) (← mkLambdaFVars args body)
  addPreDefinitions (← getLCtx, ← getLocalInstances) ps
  let mut rec' := false
  let mut entries := #[]
  for (T, n) in tys.zip ns do
    if let some i ← indOf (← whnfCore T) then rec' := i.recursive
    entries := entries.push (← mkLambdaFVars (← varsOf T) T, n)
  modify fun s => { s with blocks := s.blocks.push (rec', entries) }

/-- The fields of the constructor `c` one after the other, from the trees `rest`. `f` is the constructor at the fields before, with the type `t`. -/
partial def fieldsFrom (ty : Lean.Expr) (c : Name) (f t rest : Lean.Expr) : GenM Lean.Expr := do
  match ← whnf t with
  | .forallE n d b _ =>
    if ← isProp d then
      let some inst ← synthInstance? (mkApp (mkConst ``Decidable) d) | refuseArg (.undecided c (← addMessageContext m!"{d}"))
      let e := mkApp3 (mkConst ``dite (List.cons (mkLevelSucc (← levelOf ty)) List.nil)) (← optionOf ty) d (← instantiateMVars inst)
      let yes ← withLocal n d fun h => do mkLambdaFVars (Array.singleton h) (← fieldsFrom ty c (.app f h) (b.instantiate1 h) rest)
      return mkApp2 e yes (.lam `h (mkApp (mkConst ``Not) d) (← noneOf ty) .default)
    else if ← isTypeFormerType d then refuseArg (.typeField c n)
    else caseVal ty rest (fun _ => do noneOf ty) (fun _ _ => do noneOf ty) (do noneOf ty) fun v vs => do
      bindOpt ty d (← decOf d v) n fun x => do fieldsFrom ty c (.app f x) (b.instantiate1 x) vs
  | _ => caseVal ty rest (fun _ => do noneOf ty) (fun _ _ => do noneOf ty) (do someOf ty f) fun _ _ => do noneOf ty
end

/-! ## The program -/

/-- What is compiled for a program: the term, and the tables of its types. -/
structure Compiled where
  term : Lean.Expr
  sig : Signature
  /-- The function on trees, for a program with arguments: `term` is `kit (entry g)`. -/
  g? : Option Lean.Expr := none
  /-- The conversions in the term. -/
  defs : Defs := {}

/-- A program with its type taken apart. -/
private structure Parts where
  f : Lean.Expr
  sig : Signature
  types : Array Lean.Expr
  res : Lean.Expr

private def Parts.names (p : Parts) : Array Name := (p.sig.args.map (·.1)).toArray

/-- The value `Option Val` of `f` at the arguments on the stack `st`: the last argument is on the top. -/
private def onStack (p : Parts) (st : Lean.Expr) : GenM Lean.Expr := do
  let zero := List.cons Level.zero List.nil
  let lval := Lean.Expr.app (mkConst ``List zero) val
  let oval := Lean.Expr.app (mkConst ``Option zero) val
  let none := Lean.Expr.app (mkConst ``Option.none zero) val
  let cases (st a b : Lean.Expr) := mkApp5 (mkConst ``List.casesOn (List.cons Level.one zero)) val (.lam `l lval oval .default) st a b
  let rec go (k : Nat) (st : Lean.Expr) (as : List Lean.Expr) : GenM Lean.Expr := match k with
    | 0 => do
      let r := mkApp2 (mkConst ``Option.some zero) val (← encOf p.res (mkAppN p.f as.toArray).headBeta)
      return cases st r (.lam `v val (.lam `l lval none .default) .default)
    | k + 1 => do
      let t := p.types[k]!
      let b ← withLocal `v val fun v => withLocal `l lval fun l => do
        let e ← bindOpt val t (← decOf t v) p.names[k]! fun a => go k l (List.cons a as)
        mkLambdaFVars #[v, l] e
      return cases st none b
  go p.types.size st List.nil

/-- The parts of a program, or why its type is refused. -/
private def partsOf (f : Lean.Expr) : TermElabM (Except MessageData Parts) := do
  let ty ← instantiateMVars (← inferType f)
  match ← signatureOf ty with
  | .error m => return .error m
  | .ok sig =>
    let (types, res) ← forallBoundedTelescope ty sig.args.length fun xs r => return (← xs.mapM (inferType ·), r)
    let p : Parts := { f, sig, types, res }
    -- each argument by itself, for the place in the message
    for h : k in [0:types.size] do
      let r ← withoutModifyingEnv <| withLocalDeclD `v val fun v => ((decOf types[k] v).run).run' {}
      if let .error r := r then return .error m!"{(Place.arg k p.names[k]!).text} cannot be read: {r.text}"
    return .ok p

/-- `kit t` for the tree that the generator makes. -/
private def kitTerm (tree : GenM Lean.Expr) (sig : Signature) : TermElabM (Except MessageData Compiled) := do
  match ← tree.run.run {} with
  | (.ok tree, defs) =>
    let tree ← instantiateMVars tree
    return .ok { term := .app (mkConst ``Hydropus.IO.kit) tree, sig, defs, g? := if tree.isAppOf ``entry then some tree.appArg! else none }
  | (.error r, _) => return .error r.text

private def stackType : Lean.Expr := .app (mkConst ``List (List.cons Level.zero List.nil)) val

/-- **The term that is compiled for `f`**, or why its type is refused. It adds the conversions to the environment. -/
def programOf (f : Lean.Expr) : TermElabM (Except MessageData Compiled) := do
  match ← partsOf f with
  | .error m => return .error m
  | .ok p =>
    kitTerm (sig := p.sig) do
      if p.types.isEmpty then return .app (mkConst ``value) (.lam `u (mkConst ``Unit) (← encOf p.res f) .default)
      else return .app (mkConst ``entry) (← withLocal `st stackType fun st => do mkLambdaFVars (Array.singleton st) (← onStack p st))

/-- **The term that is compiled for a library with the functions `fs`**, with their types. It is `kit (entry g)`, where the top of the stack of `g` is the
number of the function in the list, and its arguments are below. So `entry_correct` is about a library too. -/
def libraryOf (fs : List Lean.Expr) : TermElabM (Except MessageData (Compiled × List Signature)) := do
  let mut ps : List Parts := List.nil
  for f in fs do
    match ← partsOf f with
    | .error m => return .error m!"`{f}`: {m}"
    | .ok p => ps := ps ++ List.cons p List.nil
  let parts := ps
  let t ← kitTerm (sig := default) <| withLocal `st stackType fun st => do
    let none ← noneOf val
    let b ← withLocal `v val fun v => withLocal `l stackType fun l => do
      let e ← caseVal val v (fun n => do dispatch val (← parts.mapM (onStack · l)) n) (fun _ _ => return none) (return none) fun _ _ => return none
      mkLambdaFVars #[v, l] e
    let zero := List.cons Level.zero List.nil
    let e := mkApp5 (mkConst ``List.casesOn (List.cons Level.one zero)) val (.lam `l stackType (← optionOf val) .default) st none b
    return .app (mkConst ``entry) (← mkLambdaFVars (Array.singleton st) e)
  return t.map fun c => (c, parts.map (·.sig))

end Hydropus.Entry
