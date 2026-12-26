import LeanToLambdaBox.NameString
import LeanToLambdaBox.Nested.Syntax

/-!
# Nested inductive elimination: the algorithm

`elimBlock` is the kernel's `elim_nested_inductive_fn` (Lean v4.35.0 `src/kernel/inductive.cpp`,
lines 985-1180) on the export syntax, followed by the part of `add_inductive`
(`inductive.cpp:1243-1300`) that names the auxiliary recursors (`mk_aux_rec_name_map`,
`inductive.cpp:1191`), and by the translation of the block's recursors.

Correspondence (kernel → here):
* `m_new_types` (the queue) → `ElimState.types`, processed from `qhead = 0` (`inductive.cpp:1156-1173`)
  by `processAll`; every constructor type is split at the block's parameters (`get_params`) and its
  body visited by `visit` (`replace_all_nested`, `inductive.cpp:1134`).
* `is_nested_inductive_app` (`inductive.cpp:1023`) and `replace_if_nested` (`inductive.cpp:1066`)
  → `replaceIfNested`: an application `I Ds is` of a declared inductive `I` whose parametric
  arguments `Ds` mention a type of the queue; `Ds` with a local index is an error; `I Ds` is looked
  up structurally in `ElimState.aux` (`p.first == Iparams`, `inductive.cpp:1086`); on a miss every
  type `J` of `I`'s mutual block (`I_val->get_all()`) is copied as an auxiliary type
  `_nested.J_<idx>` with the type and constructors of `J` instantiated at `I`'s levels and at `Ds`.
* `mk_unique_name` (`inductive.cpp:1001`) → `mkUnique` (`Name.appendIndexAfter` is the kernel's
  `append_after(unsigned)`).

Addition (not in the kernel): the result sort of an auxiliary type is replaced by the block's sort
when the two levels agree after `XLevel.simp` (a normalisation of result sorts to the
block's level). Metalean requires the sorts of a block to be equal (`ML Frontend/Inductive.lean:257-259`)
as elements of its level quotient (`ML Level/Quot/Basic.lean:16,24`), i.e. up to level
equivalence, so the normalisation is not needed for its acceptance (test `S2`).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

/-- An inductive type of the exported environment. -/
structure XInd where
  name : Name
  levelParams : List Name
  type : X
  numParams : Nat
  numIndices : Nat
  all : List Name
  ctors : List Name
  numNested : Nat
deriving DecidableEq, Repr, Inhabited

/-- A constructor. -/
structure XCtor where
  name : Name
  levelParams : List Name
  type : X
  induct : Name
  cidx : Nat
  numParams : Nat
  numFields : Nat
deriving DecidableEq, Repr, Inhabited

/-- A recursor rule. -/
structure XRule where
  ctor : Name
  nfields : Nat
  rhs : X
deriving DecidableEq, Repr, Inhabited

/-- A recursor. -/
structure XRec where
  name : Name
  levelParams : List Name
  type : X
  all : List Name
  numParams : Nat
  numIndices : Nat
  numMotives : Nat
  numMinors : Nat
  rules : List XRule
  k : Bool
deriving DecidableEq, Repr, Inhabited

/-- The part of the environment the elimination reads. -/
structure XEnv where
  inds : List XInd
  ctors : List XCtor
  recs : List XRec
  /-- Names declared in the environment (for the kernel's `mk_unique_name`). -/
  taken : List Name := []
deriving DecidableEq, Repr, Inhabited

def XEnv.findInd (env : XEnv) (n : Name) : Option XInd := env.inds.find? (·.name == n)
def XEnv.findCtor (env : XEnv) (n : Name) : Option XCtor := env.ctors.find? (·.name == n)
def XEnv.findRec (env : XEnv) (n : Name) : Option XRec := env.recs.find? (·.name == n)

/-- The prefix of auxiliary types (the kernel's `g_nested`). -/
def nestedPrefix : Name := `_nested

/-- One type of the queue: name, type, constructors. -/
structure QType where
  name : Name
  type : X
  ctors : List (Name × X)
  /-- For an auxiliary type, the copied type `J` (its index count is read from it). -/
  origin : Option Name
deriving Repr, Inhabited

structure ElimState where
  types : Array QType
  aux : List (X × Name) := []
  nextIdx : Nat := 1

abbrev ElimM := StateT ElimState (Except String)

section
variable (env : XEnv) (lvls : List XLevel) (np : Nat)

/-- The kernel's `mk_unique_name` with a bound on the attempts. -/
def mkUnique (n : Name) : Nat → ElimM Name
  | 0 => throw "mkUnique: fuel"
  | fuel + 1 => do
    let s ← get
    let r := Erasure.nameAppendIndex n s.nextIdx
    set { s with nextIdx := s.nextIdx + 1 }
    if env.taken.contains r then mkUnique n fuel else pure r

/-- Copy the types of `I`'s mutual block as auxiliary types for the occurrence `I Ds`
(`inductive.cpp:1097-1129`). `doms` are the parameter domains of the constructor being processed. -/
def copyBlock (doms : List X) (Iv : XInd) (us : List XLevel) (Ds : List X) : ElimM Name := do
  let nI := Iv.numParams
  let mut result : Option Name := none
  for J in Iv.all do
    let some Jv := env.findInd J | throw s!"unknown inductive {J}"
    let auxJ ← mkUnique env (nestedPrefix ++ J) 10000
    let some ty := instPi nI Ds (instL Jv.levelParams us Jv.type)
      | throw s!"ill-formed: {J} has fewer than {nI} parameters"
    modify fun s => { s with aux := s.aux ++ [(mkApps (.const J us) Ds, auxJ)] }
    if J = Iv.name then result := some auxJ
    let mut cs : List (Name × X) := []
    for c in Jv.ctors do
      let some cv := env.findCtor c | throw s!"unknown constructor {c}"
      let some cty := instPi nI Ds (instL cv.levelParams us cv.type)
        | throw s!"ill-formed: {c} has fewer than {nI} parameters"
      cs := cs ++ [(c.replacePrefix J auxJ, mkPis doms cty)]
    let qt : QType := { name := auxJ, type := mkPis doms ty, ctors := cs, origin := some J }
    modify fun s => { s with types := s.types.push qt }
  -- The kernel returns the entry created for `J = I` (`inductive.cpp:1110`); with `Iv.all`
  -- free of duplicates (as Lean's blocks are) this is the first entry of the map with key `I Ds`,
  -- which is what is returned here.
  if result.isNone then throw "copyBlock: the nested type is not in its own block"
  match (← get).aux.find? (fun p => p.1 == mkApps (.const Iv.name us) Ds) with
  | some (_, r) => pure r
  | none => throw "copyBlock: the nested type is not in its own block"

/-- The kernel's `replace_if_nested` at depth `k`. -/
def replaceIfNested (doms : List X) (k : Nat) (e : X) : ElimM (Option X) := do
  match getAppFn e with
  | .const I us =>
    match env.findInd I with
    | none => pure none
    | some Iv =>
      let args := getAppArgs e
      if args.isEmpty || args.length < Iv.numParams then return none
      let Ds := args.take Iv.numParams
      let names := (← get).types.toList.map (·.name)
      if !(Ds.any (mentions names)) then return none
      if !(Ds.all (freeRange 0 k)) then
        throw s!"invalid nested inductive datatype '{I}', nested inductive datatypes parameters cannot contain local variables."
      let Ds' := Ds.map (lowerB 0 k)
      let IAs := mkApps (.const I us) Ds'
      let auxI ← match (← get).aux.find? (fun p => p.1 == IAs) with
        | some (_, a) => pure a
        | none => copyBlock env doms Iv us Ds'
      return some (mkApps (.const auxI lvls) (paramsAt np k ++ args.drop Iv.numParams))
  | _ => pure none

/-- The kernel's `replace_all_nested` at depth `k`: top-down, a replaced subterm is not visited. -/
def visit (doms : List X) (k : Nat) (e : X) : ElimM X := do
  match ← replaceIfNested env lvls np doms k e with
  | some r => pure r
  | none =>
    match e with
    | .app f a => return .app (← visit doms k f) (← visit doms k a)
    | .lam t b => return .lam (← visit doms k t) (← visit doms (k + 1) b)
    | .forallE t b => return .forallE (← visit doms k t) (← visit doms (k + 1) b)
    | .letE t v b => return .letE (← visit doms k t) (← visit doms k v) (← visit doms (k + 1) b)
    | .proj s i x => return .proj s i (← visit doms k x)
    | e => pure e

/-- Process the constructors of queue entry `q` (`inductive.cpp:1158-1172`). -/
def processType (q : Nat) : ElimM Unit := do
  let some t := (← get).types[q]? | throw "processType: index"
  let mut cs : List (Name × X) := []
  for (c, cty) in t.ctors do
    let some (doms, body) := splitPis np cty
      | throw "invalid inductive datatype declaration, incorrect number of parameters"
    let body' ← visit env lvls np doms 0 body
    cs := cs ++ [(c, mkPis doms body')]
  modify fun s => { s with types := s.types.set! q { t with ctors := cs } }

/-- The main loop over the queue, with a bound on its length. -/
def processAll : Nat → Nat → ElimM Unit
  | 0, _ => throw "processAll: fuel"
  | fuel + 1, q => do
    if q < (← get).types.size then
      processType env lvls np q
      processAll fuel (q + 1)
    else pure ()

end

/-! ## Levels -/

/-- A light simplification of levels, used only to compare result sorts. -/
def XLevel.simp : XLevel → XLevel
  | .succ l => .succ (XLevel.simp l)
  | .max a b =>
    let a := XLevel.simp a
    let b := XLevel.simp b
    if a = .zero then b else if b = .zero then a else if a = b then a else .max a b
  | .imax a b =>
    let a := XLevel.simp a
    let b := XLevel.simp b
    match b with
    | .zero => .zero
    | .succ _ => if a = .zero then b else if a = b then a else .max a b
    | _ => if a = .zero then b else if a = b then a else .imax a b
  | l => l

/-- Replace the result sort of a type `∀ …, Sort l` by `Sort l0` when `l` and `l0` agree after
`XLevel.simp`. -/
def normSort (l0 : XLevel) : X → X
  | .forallE t b => .forallE t (normSort l0 b)
  | .sort l => if XLevel.simp l = XLevel.simp l0 then .sort l0 else .sort l
  | e => e

/-- The result sort of a type. -/
def resultSort : X → Option XLevel
  | .forallE _ b => resultSort b
  | .sort l => some l
  | _ => none

/-! ## The block translation -/

/-- The translated block and the nest map. -/
structure NestOut where
  types : List XInd
  ctors : List XCtor
  recs : List XRec
  rho : NestMap
deriving DecidableEq, Repr, Inhabited

/-- The number of `∀`s of the field telescope of a constructor type after `np` parameters. -/
def countPis : X → Nat
  | .forallE _ b => countPis b + 1
  | _ => 0

/-- Translate one recursor of the original block. -/
def transRec (ρ : NestMap) (allNames : List Name) (r : XRec) : XRec :=
  let name := match ρ.recMap.find? (fun p => p.2 == r.name) with
    | some (a, _) => a
    | none => r.name
  let aux := name != r.name
  { r with
    name
    type := ρ.sigma r.type
    all := allNames
    rules := r.rules.map fun rl =>
      { rl with
        ctor := if aux then (ρ.sigmaCtorName rl.ctor).getD rl.ctor else rl.ctor
        rhs := ρ.sigma rl.rhs } }

/-- Nested inductive elimination on the block of `main`, in the environment `env` (which holds the
block, its recursors, the containers and their constructors). -/
def elimBlock (env : XEnv) (main : Name) : Except String NestOut := do
  let some mv := env.findInd main | throw s!"unknown inductive {main}"
  let blk ← mv.all.mapM fun n => match env.findInd n with
    | some v => pure v
    | none => throw s!"unknown inductive {n}"
  let np := mv.numParams
  let lvls := mv.levelParams.map Metalean.Export.Level.param
  let qs ← blk.mapM fun v => do
    let cs ← v.ctors.mapM fun c => match env.findCtor c with
      | some cv => pure (c, cv.type)
      | none => throw s!"unknown constructor {c}"
    pure ({ name := v.name, type := v.type, ctors := cs, origin := none } : QType)
  let (_, st) ← (processAll env lvls np 100000 0).run { types := qs.toArray }
  let some l0 := resultSort mv.type | throw "the block's type is not a sort"
  let types := st.types.toList
  let allNames := types.map (·.name)
  let auxTypes := types.drop blk.length
  -- the auxiliary recursors `_nested.J_i.rec ↦ main.rec_i` (`mk_aux_rec_name_map`)
  let recMap := auxTypes.zipIdx.map fun (t, i) =>
    (Name.str t.name "rec", Erasure.nameAppendIndex (Name.str main "rec") (i + 1))
  let auxCtors := auxTypes.flatMap fun t => t.ctors.map fun (c, _) => (c, t.name)
  let ρ : NestMap := { nparams := np, lvls, aux := st.aux, auxCtors, recMap }
  let outTypes ← types.mapM fun t => do
    let nidx ← match t.origin with
      | none => pure ((blk.find? (·.name == t.name)).map (·.numIndices) |>.getD 0)
      | some J => match env.findInd J with
        | some Jv => pure Jv.numIndices
        | none => throw s!"unknown inductive {J}"
    pure ({ name := t.name, levelParams := mv.levelParams,
            type := if t.origin.isSome then normSort l0 t.type else t.type,
            numParams := np, numIndices := nidx, all := allNames,
            ctors := t.ctors.map (·.1), numNested := 0 } : XInd)
  let outCtors := types.flatMap fun t => t.ctors.zipIdx.map fun ((c, cty), i) =>
    ({ name := c, levelParams := mv.levelParams, type := cty, induct := t.name, cidx := i,
       numParams := np,
       numFields := match splitPis np cty with
         | some (_, body) => countPis body
         | none => 0 } : XCtor)
  let recNames := blk.map (fun v => Name.str v.name "rec") ++ recMap.map (·.2)
  let outRecs ← recNames.mapM fun n => match env.findRec n with
    | some r => pure (transRec ρ allNames r)
    | none => throw s!"unknown recursor {n}"
  -- The kernel rejects a declaration whose names clash (`add_inductive`); here the names of the
  -- map are checked to be distinct (`NestMap.WF`), which the soundness proof uses.
  if !(decide ρ.WF) then throw "nested elimination: the auxiliary names are not distinct"
  pure { types := outTypes, ctors := outCtors, recs := outRecs, rho := ρ }

end LeanToLambdaBox.Nested
