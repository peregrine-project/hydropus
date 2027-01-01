import Middle.LcnfCert.Table

/-!
# Run-time type codes of LCNF types (part of the search, not trusted)

`rtOf` translates an LCNF type. An inductive type becomes `mu bl j`, where `bl` has the types that contain each other with it
(its strongly connected component, sorted by their text, so that the code does not depend on where the translation starts).
-/

open Lean Lean.Compiler.LCNF Erasure

set_option autoImplicit false

namespace LcnfGen.Search

local notation "[]" => List.nil

abbrev TV := List (FVarId × RT)

/-- `Sort`, or a function to one. -/
def isTypeFormer : Lean.Expr → Bool
  | .sort _ => true
  | .forallE _ _ b _ => isTypeFormer b
  | .mdata _ e => isTypeFormer e
  | _ => false

def anyE : Lean.Expr := .const `lcAny []

/-- A field: a finished code, a type of the graph, or a function. -/
inductive Pre where
  | rt (A : RT)
  | node (e : Lean.Expr)
  | arr (a b : Pre)
  deriving Inhabited

partial def Pre.nodes : Pre → List Lean.Expr
  | .rt _ => []
  | .node e => List.cons e []
  | .arr a b => a.nodes ++ b.nodes

/-- The type of an argument (`arg`) or of a result, up to inductive types. -/
partial def preOf (tv : TV) (arg : Bool) (e : Lean.Expr) : CoreM Pre := do
  match e with
  | .mdata _ e => preOf tv arg e
  | .sort _ => return .rt .erased
  | .fvar x => return .rt ((typeIn tv x).getD .top)
  | .forallE _ d b _ =>
    if isTypeFormer e then return .rt .erased
    let a ← preOf tv true d
    let b ← preOf tv false (b.instantiate1 (.const `lcErased []))
    return .arr a b
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      if c == ``Nat then return .rt .nat
      if c == `lcErased then return .rt (if arg then .top else .erased)
      if c == `lcAny then return .rt .top
      match (← getEnv).find? c with
      | some (.inductInfo iv) => if iv.numCtors == 0 then return .rt .top else return .node e
      | _ => return .rt .top
    | .fvar x => return .rt ((typeIn tv x).getD .top)
    | _ => return .rt .top

/-- The constructors of an inductive type with the types of all their arguments, parameters first. -/
def ctorsOf (tv : TV) (e : Lean.Expr) : CoreM (List (Name × List Pre)) := do
  let .const c us := e.getAppFn | return []
  let some (.inductInfo iv) := (← getEnv).find? c | return []
  let ps := (e.getAppArgs.toList.take iv.numParams)
  let ps := ps ++ List.replicate (iv.numParams - ps.length) anyE
  iv.ctors.mapM fun k => do
    let some (.ctorInfo cv) := (← getEnv).find? k | throwError "constructor {k}"
    let mut ty ← getOtherDeclBaseType k us
    let mut as : Array Pre := #[]
    for i in List.range (cv.numParams + cv.numFields) do
      match ty with
      | .forallE _ d b _ =>
        if i < cv.numParams then
          as := as.push (.rt (if isTypeFormer d then .erased else .top))
          ty := b.instantiate1 (ps.getD i anyE)
        else
          as := as.push (← preOf tv true d)
          ty := b.instantiate1 (.const `lcErased [])
      | _ => as := as.push (.rt .top)
    return (k, as.toList)

structure Graph where
  nodes : Array Lean.Expr := #[]
  ctors : Array (List (Name × List Pre)) := #[]

partial def grow (tv : TV) (g : Graph) (e : Lean.Expr) : CoreM Graph := do
  if g.nodes.contains e || g.nodes.size > 40 then return g
  let cs ← ctorsOf tv e
  let mut g : Graph := { nodes := g.nodes.push e, ctors := g.ctors.push cs }
  for (_, as) in cs do
    for a in as do
      for e' in a.nodes do g ← grow tv g e'
  return g

partial def reach (g : Graph) (seen : List Nat) (i : Nat) : List Nat :=
  let next := (g.ctors[i]!.flatMap fun (_, as) => as.flatMap Pre.nodes).filterMap (g.nodes.idxOf? ·)
  next.foldl (fun seen j => if seen.contains j then seen else reach g (j :: seen) j) seen

partial def codeOf (g : Graph) (i : Nat) : RT :=
  let from' := reach g [] i
  let scc := (i :: from'.filter fun j => j != i && (reach g [] j).contains i)
  let scc := (scc.toArray.qsort fun a b => toString g.nodes[a]! < toString g.nodes[b]!).toList
  let rec fld (inner : Bool) : Pre → RT
    | .rt A => A
    | .node e => match g.nodes.idxOf? e with
      | some j => match scc.idxOf? j with
        | some k => if inner then .top else .self k
        | none => codeOf g j
      | none => .top
    | .arr a b => .arr (fld true a) (fld true b)
  .mu (scc.map fun j => g.ctors[j]!.map fun (n, as) => (n, as.map (fld false))) (scc.idxOf i)

partial def finish (tv : TV) : Pre → CoreM RT
  | .rt A => return A
  | .node e => do return codeOf (← grow tv {} e) 0
  | .arr a b => do return .arr (← finish tv a) (← finish tv b)

/-- The code of the type of an argument. -/
def argRT (tv : TV) (e : Lean.Expr) : CoreM RT := do
  if isTypeFormer e then return .erased
  finish tv (← preOf tv true e)

/-- The code of the type of a result. -/
def resRT (tv : TV) (e : Lean.Expr) : CoreM RT := do finish tv (← preOf tv false e)

/-- The types of the parameters and of the result. A type parameter is `erased` as a value, and the type variable
number `i` as a type. -/
def sigRT (tv0 : TV) (ps : Array (Param .pure)) (ty : Lean.Expr) : CoreM (List RT × RT × TV) := do
  let mut tv := tv0
  let mut as : Array RT := #[]
  for (p, i) in ps.toList.zipIdx do
    as := as.push (← argRT tv p.type)
    if isTypeFormer p.type then tv := (p.fvarId, .var i) :: tv
  let r ← try resRT tv (← instantiateForall ty (ps.map fun p => .fvar p.fvarId)) catch _ => pure .top
  return (as.toList, r, tv)

/-- Match a type with type variables against a type; the first binding of a variable counts. -/
partial def unify (τ : List (Nat × RT)) : RT → RT → List (Nat × RT)
  | .var i, A => if τ.any (·.1 == i) then τ else (i, A) :: τ
  | .arr a b, .arr c d => unify (unify τ a c) b d
  | .mu bl _, .mu bl' _ => (bl.zip bl').foldl (init := τ) fun τ (cs, cs') =>
      (cs.zip cs').foldl (init := τ) fun τ (c, c') => (c.2.zip c'.2).foldl (init := τ) fun τ (a, b) => unify τ a b
  | _, _ => τ

def tauList (τ : List (Nat × RT)) (n : Nat) : List RT :=
  (List.range n).map fun i => match τ.find? (·.1 == i) with
    | some (_, .self _) => .top
    | some (_, A) => A
    | none => .top

end LcnfGen.Search
