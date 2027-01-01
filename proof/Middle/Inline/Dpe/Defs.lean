import Middle.Inline.Hyd.Chk
import Middle.M4.Prims

/-!
# Dead parameters and equal functions: the checker

A **table** `T` says for some functions `f` that a call `f as` may become `g as'`, where `as'` are the `as` at the places that stay:

* dead parameters: `g` is a version of `f` without the parameters that the body does not use, or passes only to places that go;
* equal functions: `g` is another function with the same body, and all arguments stay.

`Dpe/Table.lean` finds a table and writes the target program. **Nothing is proved about that file and nothing has to be**: `okProg` compares the target with
the source, and `dpeWith` keeps the source if they do not match.

* `Entry`: the function `fn`, the function `name` that takes its place, the places that stay (`keep`), and the variables `dead` of the body of `fn` that the target does not
  bind: the parameters that go, and `let`s that only they need.
* `chk T D c c'`: `c'` is `c` without the `let`s of the variables in `D`, with calls replaced as `T` says, and no variable of `D` is used elsewhere. All
  variables keep their names.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Dpe

open LcnfProof.Impure
open Middle.Inline.Hyd (asEq ciEq ivEq)

abbrev Cd := Code .impure
abbrev Ar := Arg .impure
abbrev LV := LetValue .impure

structure Entry where
  /-- the function -/
  fn : Name
  /-- the function that takes its place -/
  name : Name
  /-- the places that stay; those after the end of the list stay too -/
  keep : List Bool := []
  /-- the variables of the body that the target does not need -/
  dead : List FVarId := []
  deriving Inhabited

abbrev Table := List Entry

def entryOf (T : Table) (f : Name) : Option Entry := T.find? (·.fn == f)

/-- The dead variables in the body of `f`. -/
def deadOf (T : Table) (f : Name) : List FVarId := match entryOf T f with
  | some e => e.dead
  | none => []

/-- The elements at the places that stay. -/
def keepL {α : Type} : List Bool → List α → List α
  | [], l => l
  | _ :: _, [] => []
  | true :: m, a :: l => a :: keepL m l
  | false :: m, _ :: l => keepL m l

/-- The elements at the places that go. -/
def dropL {α : Type} : List Bool → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | true :: m, _ :: l => dropL m l
  | false :: m, a :: l => a :: dropL m l

/-! ## Values -/

def liveA (D : List FVarId) : Ar → Bool
  | .fvar x => !D.contains x
  | _ => true

/-- The same arguments, none of them dead. -/
def chkAs (D : List FVarId) (as as' : List Ar) : Bool := asEq as as' && as.all (liveA D)

/-- `f' as'` stands for `f as`. A partial application is replaced only if it has all arguments that go. -/
def chkFn (T : Table) (D : List FVarId) (pap : Bool) (f f' : Name) (as as' : List Ar) : Bool :=
  (f == f' && chkAs D as as') || match entryOf T f with
    | some e => e.name == f' && (!pap || decide (e.keep.length ≤ as.length)) && chkAs D (keepL e.keep as) as'
    | none => false

def chkV (T : Table) (D : List FVarId) : LV → LV → Bool
  | .lit l, .lit l' => ivEq (litVal l) (litVal l')
  | .erased, .erased => true
  | .ctor i as _, .ctor i' as' _ => ciEq i i' && chkAs D as.toList as'.toList
  | .oproj i x _, .oproj i' x' _ => i == i' && x == x' && !D.contains x
  | .uproj i x _, .uproj i' x' _ => i == i' && x == x' && !D.contains x
  | .sproj n o x _, .sproj n' o' x' _ => n == n' && o == o' && x == x' && !D.contains x
  | .fap f as _, .fap f' as' _ => chkFn T D false f f' as.toList as'.toList
  | .pap f as _, .pap f' as' _ => chkFn T D true f f' as.toList as'.toList
  | .fvar x as, .fvar x' as' => x == x' && !D.contains x && chkAs D as.toList as'.toList
  | _, _ => false

/-! ## Code -/

def pIds (ps : Array (Param .impure)) : List FVarId := ps.toList.map (·.fvarId)

mutual
/-- **The checker of code.** -/
def chk (T : Table) (D : List FVarId) : Cd → Cd → Bool
  | .let d k, c' =>
    if D.contains d.fvarId then chk T D k c' else match c' with
      | .let d' k' => d.fvarId == d'.fvarId && chkV T D d.value d'.value && chk T D k k'
      | _ => false
  | .jp (.mk j _ ps _ v) k, c' => match c' with
    | .jp (.mk j' _ ps' _ v') k' => j == j' && !D.contains j && pIds ps == pIds ps' && (pIds ps).all (!D.contains ·) && chk T D v v' && chk T D k k'
    | _ => false
  | .jmp j as, c' => match c' with
    | .jmp j' as' => j == j' && !D.contains j && chkAs D as.toList as'.toList
    | _ => false
  | .cases (.mk _ _ x alts), c' => match c' with
    | .cases (.mk _ _ x' alts') => x == x' && !D.contains x && chkArr T D alts alts'.toList
    | _ => false
  | .return x, c' => match c' with
    | .return x' => x == x' && !D.contains x
    | _ => false
  | .uset x i y k _, c' => match c' with
    | .uset x' i' y' k' _ => x == x' && i == i' && y == y' && !D.contains x && !D.contains y && chk T D k k'
    | _ => false
  | .sset x i off y _ k _, c' => match c' with
    | .sset x' i' off' y' _ k' _ => x == x' && i == i' && off == off' && y == y' && !D.contains x && !D.contains y && chk T D k k'
    | _ => false
  | .unreach _, c' => match c' with
    | .unreach _ => true
    | _ => false
  | _, _ => false
def chkArr (T : Table) (D : List FVarId) : Array (Alt .impure) → List (Alt .impure) → Bool
  | ⟨l⟩, l' => chkAl T D l l'
/-- The alternatives, one by one. -/
def chkAl (T : Table) (D : List FVarId) : List (Alt .impure) → List (Alt .impure) → Bool
  | [], [] => true
  | a :: l, a' :: l' => chkA T D a a' && chkAl T D l l'
  | _, _ => false
def chkA (T : Table) (D : List FVarId) : Alt .impure → Alt .impure → Bool
  | .ctorAlt i c _, a' => match a' with
    | .ctorAlt i' c' _ => i.cidx == i'.cidx && chk T D c c'
    | _ => false
  | .default c, a' => match a' with
    | .default c' => chk T D c c'
    | _ => false
  | .alt _ _ _ h, _ => nomatch h
end

/-! ## Programs -/

/-- The declaration `d'` does what `d` does, without the parameters that go, which are in `D`. -/
def chkDecl (T : Table) (D : List FVarId) (keep : List Bool) (d d' : Decl .impure) : Bool :=
  match d.value, d'.value with
  | .code b, .code b' => declParams d' == keepL keep (declParams d) && decide (keep.length ≤ d.params.size) &&
      (dropL keep (declParams d)).all (D.contains ·) && chk T D b b'
  | .extern _, .extern _ => keep.isEmpty && d.params.size == d'.params.size
  | _, _ => false

abbrev Look := Name → Option (Decl .impure)

/-- What `okProg` asks of an entry. -/
def okEntry (T : Table) (look look' : Look) (e : Entry) : Bool :=
  match look e.fn, look' e.name with
  | some d, some d' => chkDecl T e.dead e.keep d d'
  | _, _ => false

/-- What `okProg` asks of a function of the source: it is a function of the target, with the same parameters. -/
def okOld (T : Table) (look' : Look) (d : Decl .impure) : Bool :=
  match look' d.name with
  | some d' => chkDecl T (deadOf T d.name) [] d d'
  | none => false

/-- **The condition on the target `ds'`.** `prim` says which names are builtins: a new function has none of them. -/
def okProg (T : Table) (prim : Name → Bool) (look look' : Look) (ds ds' : Array (Decl .impure)) : Bool :=
  T.all (okEntry T look look') && ds.all (okOld T look') && ds'.all fun d' => (look d'.name).isSome || !prim d'.name

def lookIn (ds : Array (Decl .impure)) : Look := fun f => ds.find? (·.name == f)

/-- **The target `ds'`, if it passes the check, else the source.** -/
def dpeWith (T : Table) (pr : Middle.M4.Prims) (ds ds' : Array (Decl .impure)) : Array (Decl .impure) :=
  if okProg T (fun f => (pr f).isSome) (lookIn ds) (lookIn ds') ds ds' then ds' else ds

end Middle.Inline.Dpe
