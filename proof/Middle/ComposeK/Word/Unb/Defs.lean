import Middle.LBoxNat.ShrinkSPass

/-!
# A structure of which the program reads one field is represented by that field

`UInt64` is a structure around `BitVec 64`, this one around `Fin (2 ^ 64)`, and `Fin n` is a number with a proof. In λ□ a word
is then a number in three constructors. The pass `unbProg` represents an inductive type by the first field of its first
constructor, if the program

* builds its values only by full applications of that constructor, and
* reads of its values only that field, in each `case` and each projection.

These are conditions on the program (`unbT` gives `none` where one fails), so there is no list of types: `UInt8` … `UInt64`,
`USize`, `BitVec`, `Fin` and `Subtype` meet them wherever the program does not read the erased proof.

* `TySet`: the represented types, each with its number of parameters and fields.
* `UB T t t'`: the relation between a term and its represented form. `unbT_ub`: the function gives related terms.
* `tySet`: the types of a program that meet the conditions. `Bool` and `Decidable` are the results of the realised operations
  and keep their constructors.

Counterpart: MetaRocq's unboxing of one-constructor inductive types (`transform_unboxing`), there for types with one relevant
argument.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (encLit?)
open AsmNat (boolInd decInd)
open Middle (noOcc)

namespace Middle.Word

open Middle.LBoxNat

/-- The represented types: the numbers of parameters and of fields. -/
abbrev TySet := InductiveId → Option (Nat × Nat)

/-- `□` for the fields that the branch does not read. -/
def boxLets : List BinderName → LBTerm → LBTerm
  | [], b => b
  | n :: ns, b => .letIn n .box (boxLets ns b)

/-! ## The function -/

/-- A represented term, or a constructor of a represented type with `n` arguments so far, of which `v` is the field. -/
inductive UT where
  | tm (t : LBTerm)
  | part (np nf n : Nat) (v : Option LBTerm)

/-- A represented term; an incomplete constructor is none. -/
def UT.get : UT → Option LBTerm
  | .tm t => some t
  | .part .. => none

/-- One more argument. -/
def UT.app : UT → LBTerm → Option UT
  | .tm f, a => some (.tm (.app f a))
  | .part np nf n v, a =>
    let v' := if n = np then some a else v
    if n + 1 = np + nf then v'.map .tm else some (.part np nf (n + 1) v')

/-- A branch reads no field but the first. `b` has the fields as its innermost `nf` variables, the last one at index `0`. -/
def readsFirst (nf : Nat) (b : LBTerm) : Bool := (List.range (nf - 1)).all fun j => noOcc j b

mutual
/-- The represented form of a term, or `none` where a condition fails. -/
def unbT (T : TySet) : LBTerm → Option UT
  | .box => some (.tm .box)
  | .bvar i => some (.tm (.bvar i))
  | .fvar x => some (.tm (.fvar x))
  | .lambda na b => do some (.tm (.lambda na (← (← unbT T b).get)))
  | .letIn na b c => do some (.tm (.letIn na (← (← unbT T b).get) (← (← unbT T c).get)))
  | .app f a => do (← unbT T f).app (← (← unbT T a).get)
  | .const k => some (.tm (.const k))
  | .construct i c as =>
    match T i with
    | some (np, nf) => if c = 0 ∧ as = [] then some (.part np nf 0 none) else none
    | none => do some (.tm (.construct i c (← unbL T as)))
  | .case (i, np) d bs =>
    match T i with
    | some (np', nf) => do
      let d' ← (← unbT T d).get
      match bs, ← unbB T bs with
      | [(n :: ns, b)], [(_, b')] =>
        if np = np' ∧ ns.length + 1 = nf ∧ readsFirst nf b then some (.tm (.letIn n d' (boxLets ns b'))) else none
      | _, _ => none
    | none => do some (.tm (.case (i, np) (← (← unbT T d).get) (← unbB T bs)))
  | .proj p d =>
    match T p.indType with
    | some (np, _) => do
      let d' ← (← unbT T d).get
      if p.paramCount = np ∧ p.fieldIdx = 0 then some (.tm d') else none
    | none => do some (.tm (.proj p (← (← unbT T d).get)))
  | .fix ds i => do some (.tm (.fix (← unbD T ds) i))
  | .prim p => some (.tm (.prim p))
/-- `unbT` on arguments. -/
def unbL (T : TySet) : List LBTerm → Option (List LBTerm)
  | [] => some []
  | a :: as => do some ((← (← unbT T a).get) :: (← unbL T as))
/-- `unbT` on branches. -/
def unbB (T : TySet) : List (List BinderName × LBTerm) → Option (List (List BinderName × LBTerm))
  | [] => some []
  | (ns, b) :: bs => do some ((ns, ← (← unbT T b).get) :: (← unbB T bs))
/-- `unbT` on the bodies of a fixpoint. -/
def unbD (T : TySet) : List (@FixDef LBTerm) → Option (List (@FixDef LBTerm))
  | [] => some []
  | ⟨nm, b, r⟩ :: ds => do some (⟨nm, ← (← unbT T b).get, r⟩ :: (← unbD T ds))
end

/-- The represented form of a complete term. -/
def unb (T : TySet) (t : LBTerm) : Option LBTerm := (unbT T t).bind UT.get

/-- The represented form of a declaration. -/
def unbDecl (T : TySet) : Kername × GlobalDecl → Option (Kername × GlobalDecl)
  | (k, .constantDecl ⟨some b⟩) => do some (k, .constantDecl ⟨some (← unb T b)⟩)
  | d => some d

/-- The represented form of a program. -/
def unbAll (T : TySet) (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) := do
  some (← p.1.mapM (unbDecl T), ← unb T p.2)

/-! ## The types -/

/-- A type that can be represented: the environment gives its first constructor `np` parameters and `nf > 0` fields, it is no
proposition, and it is not the type of a result of an operation. -/
def tyOkB (L : GlobalDeclarations) (i : InductiveId) (np nf : Nat) : Bool :=
  i != boolInd && i != decInd && decide (0 < nf) &&
    match ctorIsPropParsDecl L i 0 with
    | some (false, np', cd) => np' == np && cd.nargs == nf
    | _ => false

/-- The numbers of a type that can be represented and has one constructor. -/
def tyOf (L : GlobalDeclarations) (i : InductiveId) : Option (Nat × Nat) :=
  match lookupInd L i, ctorIsPropParsDecl L i 0 with
  | some (_, b), some (false, np, cd) =>
    if b.ctors.length = 1 ∧ tyOkB L i np cd.nargs then some (np, cd.nargs) else none
  | _, _ => none

/-- The one-type set. -/
def single (i : InductiveId) (n : Nat × Nat) : TySet := fun j => if j == i then some n else none

/-- The types that a program declares. -/
def indsOf (L : GlobalDeclarations) : List InductiveId :=
  L.flatMap fun d => match d.2 with
    | .inductiveDecl m => (List.range m.bodies.length).map fun k => ⟨d.1, k⟩
    | .constantDecl _ => []

/-- **The types of the program that meet the conditions**, each tried alone. -/
def tyList (p : GlobalDeclarations × LBTerm) : List (InductiveId × Nat × Nat) :=
  (indsOf p.1).filterMap fun i => (tyOf p.1 i).bind fun n =>
    if (unbAll (single i n) p).isSome then some (i, n) else none

/-- A list of types as a set. -/
def setOf (l : List (InductiveId × Nat × Nat)) : TySet := fun i => (l.find? (·.1 == i)).map (·.2)

/-- The check of a list of types against the environment. -/
def tysOkB (L : GlobalDeclarations) (l : List (InductiveId × Nat × Nat)) : Bool := l.all fun e => tyOkB L e.1 e.2.1 e.2.2

/-- **The pass**: the program with the types of `tyList` represented by their field. -/
def unbProg (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let l := tyList p
  if tysOkB p.1 l then (unbAll (setOf l) p).getD p else p

/-! ## The relation -/

mutual
/-- **A term and its represented form.** The congruence of `λ` is for binders other than `limbs`, as in `SS`; `enc` relates an
encoding of a number to itself. -/
inductive UB (T : TySet) : LBTerm → LBTerm → Prop
  | box : UB T .box .box
  | bvar (n : Nat) : UB T (.bvar n) (.bvar n)
  | fvar (x : FVarId) : UB T (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : UB T b b' → isLimbs na = false → UB T (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : UB T b b' → UB T c c' → UB T (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : UB T f f' → UB T a a' → UB T (.app f a) (.app f' a')
  | const (k : Kername) : UB T (.const k) (.const k)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : T i = none → UBL T as as' →
      UB T (.construct i c as) (.construct i c as')
  | case {i : InductiveId} {np : Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : T i = none →
      UB T d d' → UBB T bs bs' → UB T (.case (i, np) d bs) (.case (i, np) d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : T p.indType = none → UB T d d' → UB T (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : UBD T ds ds' → UB T (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : UB T (.prim p) (.prim p)
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none → closedn 0 (.lambda na b) = true →
      UB T (.lambda na b) (.lambda na b)
  /-- A full application of the constructor is its field. -/
  | field {i : InductiveId} {np nf : Nat} {as : List LBTerm} {a a' : LBTerm} : T i = some (np, nf) →
      as.length = np + nf → as[np]? = some a → UB T a a' → UB T (mkApps (.construct i 0 []) as) a'
  /-- A `case` binds the field. -/
  | caseF {i : InductiveId} {np nf : Nat} {d d' b b' : LBTerm} {n : BinderName} {ns : List BinderName} :
      T i = some (np, nf) → UB T d d' → ns.length + 1 = nf → (∀ j, j + 1 < nf → noOcc j b = true) → UB T b b' →
      UB T (.case (i, np) d [(n :: ns, b)]) (.letIn n d' (boxLets ns b'))
  /-- The projection to the field. -/
  | projF {p : ProjectionInfo} {nf : Nat} {d d' : LBTerm} : T p.indType = some (p.paramCount, nf) → p.fieldIdx = 0 →
      UB T d d' → UB T (.proj p d) d'
/-- `UB` on arguments. -/
inductive UBL (T : TySet) : List LBTerm → List LBTerm → Prop
  | nil : UBL T [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : UB T a a' → UBL T as as' → UBL T (a :: as) (a' :: as')
/-- `UB` on branches. -/
inductive UBB (T : TySet) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : UBB T [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      UB T b b' → UBB T bs bs' → UBB T ((ns, b) :: bs) ((ns, b') :: bs')
/-- `UB` on the bodies of a fixpoint. -/
inductive UBD (T : TySet) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : UBD T [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      UB T b b' → UBD T ds ds' → UBD T (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

/-- What the simulation asks of the types: the environment declares them so, and no operation has a result in them. -/
structure TysOK (L : GlobalDeclarations) (T : TySet) : Prop where
  bool : T boolInd = none
  dec : T decInd = none
  decl : ∀ i np nf, T i = some (np, nf) → 0 < nf ∧ ∃ cd : ConstructorBody,
    ctorIsPropParsDecl L i 0 = some (false, np, cd) ∧ cd.nargs = nf

end Middle.Word
