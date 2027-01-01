import Middle.M4.Prims

/-!
# Functions that match first and then return a function: the rewriting

`ackF 0 = pap succ`, `ackF (n + 1) = pap step n`: each call of `ackF` builds a closure, which the caller then applies. If all results of `f`
are partial applications that miss `m` arguments, `f` gets a **version** `g` with `m` more parameters `ys`. Its body is that of `f`, and where `f`
returns `x`, the version returns `x ys`. A call `f as` becomes the partial application `pap g as`. Where the result was applied,
`Inline/Spec` then makes a direct call `g as bs`.

* `Entry`: the function `fn`, the name of its version, and the number `miss` of arguments that its results miss.
* `cheapC`: **the condition on the body** that the proof needs. It has no call (but of a builtin, or of a function in the table, which is a partial application
  afterwards), no application and no join point. That a version does not do more work is a matter of the choice of the table (`Table.lean`).
* `etaC`: the body of the version.
* `arWith T P ds`: the program with the versions of `T`, for **any** table `T`; an entry that fails `okEntry` is left out.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure

abbrev Cd := Code .impure
abbrev Ar := Arg .impure
abbrev LV := LetValue .impure

structure Entry where
  /-- the function -/
  fn : Name
  /-- the name of the version -/
  name : Name
  /-- the number of arguments that the results miss -/
  miss : Nat
  deriving Inhabited

abbrev Table := List Entry

def entryOf (T : Table) (f : Name) : Option Entry := T.find? (·.fn == f)

/-! ## The rewriting -/

/-- A call of a function in the table becomes the partial application of its version. -/
def arLV (T : Table) (v : LV) : LV := match v with
  | .fap f as _ => match entryOf T f with
    | some e => .pap e.name as
    | none => v
  | _ => v

mutual
def arC (T : Table) : Cd → Cd
  | .let d k => .let { d with value := arLV T d.value } (arC T k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (arC T v)) (arC T k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (arAs T alts))
  | .uset x i y k h => .uset x i y (arC T k) h
  | .sset x i off y ty k h => .sset x i off y ty (arC T k) h
  | c => c
def arAs (T : Table) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨arAl T l⟩
def arAl (T : Table) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => arA T a :: arAl T l
def arA (T : Table) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (arC T c) h
  | .ctorAlt i c h => .ctorAlt i (arC T c) h
  | .default c => .default (arC T c)
end

def arDecl (T : Table) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (arC T b)
    | e => e }

/-! ## The condition on the body -/

/-- Operations on numbers that take constant time on numbers of one word. -/
def cheapOp (f : Name) : Bool :=
  f == ``Nat.beq || f == ``Nat.ble || f == ``Nat.blt || f == ``Nat.sub || f == ``Nat.add || f == ``Nat.pred || f == ``Nat.succ

/-- A value that is found without running the body of a function. -/
def cheapV (T : Table) (P : IProg) : LV → Bool
  | .lit _ | .erased => true
  | .oproj .. | .uproj .. | .sproj .. => true
  | .ctor .. | .pap .. => true
  | .fap f _ _ => (entryOf T f).isSome || (P.decl? f).isNone
  | _ => false

/-- The value is a partial application that misses `m` arguments. -/
def missB (P : IProg) (m : Nat) : LV → Bool
  | .pap f as _ => P.arity? f == some (as.size + m)
  | _ => false

mutual
/-- The body is cheap, and it returns only variables of `R` and variables that it binds to partial applications that miss `m` arguments. It binds no
variable of `ys`. -/
def cheapC (T : Table) (P : IProg) (m : Nat) (ys : List FVarId) (R : List FVarId) : Cd → Bool
  | .let d k => cheapV T P d.value && !ys.contains d.fvarId &&
      cheapC T P m ys (if missB P m d.value then d.fvarId :: R else R.filter (· != d.fvarId)) k
  | .cases (.mk _ _ _ alts) => cheapAs T P m ys R alts
  | .return x => R.contains x
  | _ => false
def cheapAs (T : Table) (P : IProg) (m : Nat) (ys : List FVarId) (R : List FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => cheapAl T P m ys R l
def cheapAl (T : Table) (P : IProg) (m : Nat) (ys : List FVarId) (R : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => cheapA T P m ys R a && cheapAl T P m ys R l
def cheapA (T : Table) (P : IProg) (m : Nat) (ys : List FVarId) (R : List FVarId) : Alt .impure → Bool
  | .alt _ _ c _ => cheapC T P m ys R c
  | .ctorAlt _ c _ => cheapC T P m ys R c
  | .default c => cheapC T P m ys R c
end

/-! ## The version -/

/-- The new parameters. -/
def newP (f : Name) (i : Nat) : FVarId := ⟨.num (.str f "_ar") i⟩
def newPs (e : Entry) : List FVarId := (List.range e.miss).map fun i => newP e.name (i + 1)

/-- `x ys` is returned. -/
def retApp (z : FVarId) (ys : List FVarId) (x : FVarId) : Cd :=
  .let { fvarId := z, binderName := z.name, type := ImpureType.tobject, value := .fvar x (ys.map .fvar).toArray } (.return z)

mutual
/-- The body of the version: where the function returns `x`, the version returns `x ys`. -/
def etaC (z : FVarId) (ys : List FVarId) : Cd → Cd
  | .let d k => .let d (etaC z ys k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (etaAs z ys alts))
  | .return x => retApp z ys x
  | c => c
def etaAs (z : FVarId) (ys : List FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨etaAl z ys l⟩
def etaAl (z : FVarId) (ys : List FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => etaA z ys a :: etaAl z ys l
def etaA (z : FVarId) (ys : List FVarId) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (etaC z ys c) h
  | .ctorAlt i c h => .ctorAlt i (etaC z ys c) h
  | .default c => .default (etaC z ys c)
end

def newParam (y : FVarId) : Param .impure := { fvarId := y, binderName := y.name, type := ImpureType.tobject, borrow := false }

/-- **The version of `d` for the entry `e`**, before the calls are rewritten. -/
def verDecl (d : Decl .impure) (e : Entry) : Decl .impure :=
  { d with name := e.name, params := d.params ++ ((newPs e).map newParam).toArray, value := match d.value with
    | .code b => .code (etaC (newP e.name 0) (newPs e) b)
    | v => v }

/-! ## What the pass checks -/

def nodup : List FVarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodup xs

/-- **The condition on an entry**, in the table `T`: the body is cheap, the new parameters are new, and so is the name of the version. -/
def okEntry (T : Table) (P : IProg) (e : Entry) : Bool :=
  (match P.decl? e.fn with
    | some d => (match d.value with
      | .code b => cheapC T P e.miss (newPs e) [] b
      | .extern _ => false) && nodup (declParams d ++ newPs e)
    | none => false) && decide (0 < e.miss) && (P.arity? e.name).isNone

def nodupN : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupN xs

/-- **The condition on a table**: all entries satisfy theirs, with this table, and no function and no version occurs twice. -/
def okTable (P : IProg) (T : Table) : Bool :=
  T.all (okEntry T P) && nodupN (T.map (·.fn)) && nodupN (T.map (·.name))

def versions (ds : Array (Decl .impure)) (T : Table) : List (Decl .impure) :=
  T.filterMap fun e => (ds.find? (·.name == e.fn)).map fun d => verDecl d e

/-- **The program with the versions of `T`**, for any `T`: a table that fails the check changes nothing. -/
def arWith (T : Table) (P : IProg) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if okTable P T then (ds ++ (versions ds T).toArray).map (arDecl T) else ds

end Middle.Inline.Arity
