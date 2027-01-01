import Lean

/-!
# First-order types

The types of the arguments and results of a compiled function. The class is defined on Lean's types, by the declarations of the inductive types
alone:

* `Nat` is first order;
* an inductive type at given parameters is first order if each field of each constructor is a proof, a type, or of a first-order type.

So a type is refused for one of the reasons in `Reason`, each a property of the source:

* a field is a function, or a function is the type itself;
* the type is a proposition, a universe, or a quotient or another constant without constructors;
* the type of a field is computed from a value (`match n with | 0 => Nat | _ => Bool`);
* an inductive type has a type as an index, and not as a parameter (`Perfect : Type → Type 1`): then one declaration can have infinitely many instances.

`tableOf` decides this. It gives the **table** of the type: one row for each instance of an inductive type that occurs, with a constructor's fields
as numbers of rows. So a recursive or mutual or nested type has a finite table, and there is no list of type names in this file.

The instances are found at the parameters that are types: `Fin 3` and `Fin 4` have one row, since numbers in a type are erased.

**Data of the run-time system.** In the kernel's declarations `Array` and `String` are structures and get their rows as such. A type
whose objects have another form in memory gets it in `Row.special`: this is the one place for the interface of arrays and strings.
-/

open Lean Meta

namespace Hydropus.Entry

/-- A field of a constructor. -/
inductive Field where
  /-- A proof or a type: no value is kept. -/
  | erased
  /-- A value of the type in this row. -/
  | row (i : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A constructor with its fields, without the parameters of the type. -/
structure Ctor where
  /-- The full name. -/
  name : Name
  /-- The names of the fields, and what they are. -/
  fields : List (Name × Field)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One instance of a type. -/
inductive Row where
  /-- The natural numbers. -/
  | nat
  /-- An inductive type: its name, its number of parameters, and its constructors in order. -/
  | data (ind : Name) (params : Nat) (ctors : List Ctor)
  /-- A type whose objects are made by the run-time system. No row is made in this form yet. -/
  | special (ind : Name) (elems : List Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rows of a type and of all types in it. -/
abbrev Table := Array Row

/-- Every field names a row of the table. -/
def Table.closed (T : Table) : Bool := T.all fun
  | .nat => true
  | .data _ _ cs => cs.all fun c => c.fields.all fun
    | (_, .erased) => true
    | (_, .row i) => i < T.size
  | .special _ es => es.all (· < T.size)

/-- Why a type is not first order. -/
inductive Reason where
  | function (ty : MessageData)
  | noData (ty : MessageData)
  | noCtors (ty : MessageData)
  | computed (ty : MessageData)
  | typeIndex (ty : MessageData)
  | open_ (ty : MessageData)

/-- The text of a reason. -/
def Reason.text : Reason → MessageData
  | .function ty => m!"it contains a function, of the type{indentD ty}"
  | .noData ty => m!"it contains a proposition or a universe where a value is needed:{indentD ty}"
  | .noCtors ty => m!"it contains a type without constructors, such as a quotient or an axiom:{indentD ty}"
  | .computed ty => m!"it contains a type that is computed from a value:{indentD ty}"
  | .typeIndex ty => m!"it contains an inductive type with a type as an index:{indentD ty}"
  | .open_ ty => m!"it is not closed:{indentD ty}"

/-- The rows found so far, with the instance that each belongs to. A row is reserved before its fields are read. -/
structure State where
  keys : Array Expr := #[]
  rows : Table := #[]

/-- The search. -/
abbrev SearchM := ExceptT Reason (StateT State MetaM)

/-- Ends the search with a reason. -/
def refuse {α : Type} (r : Reason) : SearchM α := ExceptT.mk (pure (.error r))

/-- A term is a type, or a function to types. -/
def isTypeArg (e : Expr) : MetaM Bool := do
  if ← isProof e then return false
  isTypeFormer e

/-- The mark for a value in a type. -/
private def mark : Expr := .const `Hydropus.Entry.value List.nil

/-- The instance that a type belongs to: definitions are unfolded, and values are marks. -/
partial def keyOf (e : Expr) : MetaM Expr := do
  let e ← whnf e
  match e with
  | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← keyOf b)
  | .forallE .. => return e
  | _ =>
    let args ← e.getAppArgs.mapM fun a => do if ← isTypeArg a then keyOf a else return mark
    return mkAppN e.getAppFn args

mutual
/-- The row of a type. -/
partial def rowOf (ty : Expr) : SearchM Nat := do
  let shown ← addMessageContext m!"{ty}"
  let ty ← whnf ty
  match ty with
  | .forallE .. => refuse (if ← isProp ty then .noData shown else .function shown)
  | .sort _ => refuse (.noData shown)
  | _ =>
  if ← isProp ty then refuse (.noData shown)
  let key ← keyOf ty
  if let some i := (← get).keys.findIdx? (· == key) then return i
  let i := (← get).keys.size
  let .const n us := ty.getAppFn | refuse (.computed shown)
  match (← getEnv).find? n with
  | some (.inductInfo info) =>
    modify fun s => { keys := s.keys.push key, rows := s.rows.push .nat }
    if n == ``Nat then return i
    let args := ty.getAppArgs
    for a in args.extract info.numParams args.size do
      if ← isTypeArg a then refuse (.typeIndex shown)
    let ps := args.extract 0 info.numParams
    let cs ← info.ctors.mapM fun c => do
      return { name := c, fields := ← fieldsOf (← instantiateForall (← inferType (.const c us)) ps) }
    modify fun s => { s with rows := s.rows.set! i (.data n info.numParams cs) }
    return i
  | some (.recInfo _) | some (.defnInfo _) => refuse (.computed shown)
  | _ => refuse (.noCtors shown)

/-- The fields of a constructor, from its type at the parameters. The type of a field may use the fields before it. -/
partial def fieldsOf (ty : Expr) : SearchM (List (Name × Field)) := do
  match ← whnf ty with
  | .forallE n d b bi =>
    if (← isProp d) || (← isTypeFormerType d) then withField n bi d b .erased
    else withField n bi d b (.row (← rowOf d))
  | _ => return List.nil

/-- The remaining fields, after the field `f`. -/
partial def withField (n : Name) (bi : BinderInfo) (d b : Expr) (f : Field) : SearchM (List (Name × Field)) := fun s =>
  withLocalDecl n bi d fun x => do
    let (r, s) ← (fieldsOf (b.instantiate1 x)).run s
    return (r.map ((n, f) :: ·), s)
end

/-- **The decision for a type**: its row is the first one of the table. -/
def tableOf (ty : Expr) : MetaM (Except Reason Table) := do
  let ty ← instantiateMVars ty
  if ty.hasFVar || ty.hasMVar || ty.hasLevelParam then return .error (.open_ m!"{ty}")
  let (r, s) ← (rowOf ty).run {}
  return r.map fun _ => s.rows

/-- The type of a function, with the tables of its arguments and its result. A closed value has no arguments. -/
structure Signature where
  /-- The arguments: the name in the type, and the table. -/
  args : List (Name × Table)
  /-- The result. -/
  res : Table
  deriving Repr, BEq, Inhabited

/-- Where a refused type stands. -/
inductive Place where
  | arg (i : Nat) (n : Name)
  | result

/-- The text of a place. -/
def Place.text : Place → MessageData
  | .arg i n => m!"the type of argument {i + 1} (`{n}`)"
  | .result => m!"the type of the result"

/-- **The decision for the type of a program** `A₁ → … → Aₙ → B`: all are first order, and no type depends on an argument. -/
partial def signatureOf (ty : Expr) : MetaM (Except MessageData Signature) := go List.nil ty
where
  go (args : List (Name × Table)) (ty : Expr) : MetaM (Except MessageData Signature) := do
    match ← whnf ty with
    | .forallE n d b _ =>
      let p := Place.arg args.length n
      if b.hasLooseBVars then return .error m!"the type of the program depends on the value of argument {args.length + 1} (`{n}`)"
      if ← isProp d then return .error m!"{p.text} is a proposition:{indentExpr d}"
      match ← tableOf d with
      | .error r => return .error m!"{p.text} is not first order: {r.text}"
      | .ok T => go ((n, T) :: args) b
    | r =>
      match ← tableOf r with
      | .error e => return .error m!"{Place.result.text} is not first order: {e.text}"
      | .ok T => return .ok { args := args.reverse, res := T }

end Hydropus.Entry
