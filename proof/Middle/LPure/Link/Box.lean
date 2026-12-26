import E2E.NatWrap
import Middle.LPure.Link.Read
import Middle.M4.Prims
import Middle.Uncurry.Dead

/-!
# From a λpure program of Peregrine to a program of Hydropus

`peregrine lean-ir` gives every variable an object type and stores the result of a comparison, a scalar `0` or `1`, in objects.
Hydropus asks that a comparison is bound at `UInt8` and that a scalar is boxed before it is used as an object.

* `boxC`: the result of a comparison is a `UInt8`; it is boxed at once, unless the code that follows is a `cases` on it and
  nothing else reads it. The box of `0`/`1` is the **number** `0`/`1` at an object type, as in the wrappers of
  `E2E.NatW.wrapBodyB`: then the values of the program do not change. Every other scalar gets an object type, and a scalar
  literal is the `Nat` literal of its value.
* An application of a closure to several arguments is a chain of applications to one argument (`apLet`): `lean-ir` applies a
  closure to its environment and its argument at once, and the gate of Hydropus accepts one argument only.
* `toHyd p r`: the declarations that the root of `p` reaches, translated by `boxC`, and the entry `passB.main`.
  It refuses a program for the reasons in its definition and in `namesOk`, and for no other.
* `builtinsFirst`: the meaning of the program that is read, with Peregrine's order of lookup.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open LcnfProof.PassB.N (natPrimsB)

/-! ## The source semantics -/

/-- The program of the declarations `ds`; a builtin is found before a declaration of its name, as in `iprog_of` of
Peregrine. -/
def builtinsFirst (ds : Array (Decl .impure)) : IProg where
  decl? f := if (natPrimsB f).isSome then none else ds.find? (·.name == f)
  prim? := natPrimsB

/-! ## Boxes -/

/-- The scalar types. -/
def scalarTys : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]

/-- The type of objects for a scalar type, and the type itself for another. -/
def objTy : Lean.Expr → Lean.Expr
  | .const n ls => if scalarTys.contains n then tobj else .const n ls
  | t => t

/-- A binder at an object type. -/
def boxP (p : Param .impure) : Param .impure := { p with type := objTy p.type }

/-- A scalar literal as the `Nat` literal of its value. -/
def boxLit : LitValue → LitValue
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 v => .nat v.toNat
  | .uint16 v => .nat v.toNat
  | .uint32 v => .nat v.toNat
  | .uint64 v => .nat v.toNat
  | .usize v => .nat v.toNat

def boxV : LetValue .impure → LetValue .impure
  | .lit l => .lit (boxLit l)
  | v => v

/-- The name `x.s`. -/
def sub (x : FVarId) (s : String) : FVarId := ⟨.str x.name s⟩

/-- The branch of `b`: `let y := b; jmp j y` with the number `b` at an object type. -/
def boxAlt (x : FVarId) (b : Bool) : Alt .impure :=
  let y := sub x (if b then "t" else "f")
  .ctorAlt (E2E.NatW.boolAltInfo b)
    (.let (mkLet y tobj (.lit (.nat (if b then 1 else 0)))) (.jmp (sub x "j") #[.fvar y]))

/-- `let x := f as; k` with the scalar result of the comparison `f` boxed: `jp j x := k; let s : UInt8 := f as; cases s …`. -/
def boxLet (x : FVarId) (f : Name) (as : Array (Arg .impure)) (k : Code .impure) : Code .impure :=
  .jp (.mk (sub x "j") `jp #[mkParam x tobj] tobj k)
    (.let (mkLet (sub x "s") (tcon ``UInt8) (.fap f as))
      (.cases ⟨``UInt8, tobj, sub x "s", #[boxAlt x false, boxAlt x true]⟩))

/-- The application to two or more arguments that a value is. -/
def apOf? : LetValue .impure → Option (FVarId × List (Arg .impure))
  | .fvar y as => if 2 ≤ as.size then some (y, as.toList) else none
  | _ => none

/-- The name `x.i`. -/
def stepV (x : FVarId) (i : Nat) : FVarId := ⟨.num x.name i⟩

/-- `let x.i := y a; let x.(i+1) := x.i b; …; let x.r := … c; jmp x.j x.r`. -/
def chain (x : FVarId) : Nat → FVarId → List (Arg .impure) → Code .impure
  | i, y, a :: b :: l => .let (mkLet (stepV x i) tobj (.fvar y #[a])) (chain x (i + 1) (stepV x i) (b :: l))
  | _, y, as => .let (mkLet (sub x "r") tobj (.fvar y as.toArray)) (.jmp (sub x "j") #[.fvar (sub x "r")])

/-- No argument after the place of `x.i` is `x.i`. -/
def chainOk (x : FVarId) : Nat → List (Arg .impure) → Bool
  | i, _ :: b :: l => !Middle.Known.argsMention (stepV x i) (b :: l).toArray && chainOk x (i + 1) (b :: l)
  | _, _ => true

/-- `let x := y a₁ … aₙ; k` with one argument in each application, as the gate of Hydropus asks: `jp x.j x := k; …`. -/
def apLet (x y : FVarId) (as : List (Arg .impure)) (k : Code .impure) : Code .impure :=
  .jp (.mk (sub x "j") `jp #[mkParam x tobj] tobj k) (chain x 0 y as)

/-- No new name of `apLet` hides a variable that the application still reads. The reader gives no such names; if there is one, the
application stays as it is, and the gate refuses it. -/
def apOk (x y : FVarId) (as : List (Arg .impure)) : Bool :=
  y != sub x "j" && !Middle.Known.argsMention (sub x "j") as.toArray && chainOk x 0 as

/-- The comparison that a value calls. -/
def cmpOf? : LetValue .impure → Option (Name × Array (Arg .impure))
  | .fap f as _ => if E2E.NatW.boolOps.contains f then some (f, as) else none
  | _ => none

/-- The code is a `cases` on `x` whose branches do not mention `x`. -/
def onlyCases (x : FVarId) : Code .impure → Bool
  | .cases (.mk _ _ d alts) => d == x && !Middle.Dead.mentionsAs x alts
  | _ => false

mutual
/-- **The boxes.** `U`: the variables that hold a `UInt8`; it determines the type name of a `cases`, which has no meaning. -/
def boxC (U : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    match cmpOf? d.value with
    | some (f, as) =>
      if onlyCases d.fvarId k then
        .let (mkLet d.fvarId (tcon ``UInt8) (.fap f as)) (boxC (d.fvarId :: U) k)
      else if Middle.Known.argsMention (sub d.fvarId "j") as then .let d (boxC (U.erase d.fvarId) k)
      else boxLet d.fvarId f as (boxC (U.erase d.fvarId) k)
    | none =>
      match apOf? d.value with
      | some (y, as) =>
        if apOk d.fvarId y as then apLet d.fvarId y as (boxC (U.erase d.fvarId) k)
        else .let (mkLet d.fvarId (objTy d.type) (boxV d.value)) (boxC (U.erase d.fvarId) k)
      | none => .let (mkLet d.fvarId (objTy d.type) (boxV d.value)) (boxC (U.erase d.fvarId) k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n (ps.map boxP) (objTy t) (boxC U v)) (boxC U k)
  | .cases (.mk _ t d alts) => .cases (.mk (if U.contains d then ``UInt8 else `passB) t d (boxAs U alts))
  | .uset x i y k h => .uset x i y (boxC U k) h
  | .sset x i off y ty k h => .sset x i off y ty (boxC U k) h
  | c => c

def boxAs (U : List FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨boxAl U l⟩

def boxAl (U : List FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => boxA U a :: boxAl U l

def boxA (U : List FVarId) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (boxC U c) h
  | .ctorAlt i c h => .ctorAlt i (boxC U c) h
  | .default c => .default (boxC U c)
end

/-- A declaration with boxes. -/
def boxDecl (d : Decl .impure) : Decl .impure :=
  { d with
    type := objTy d.type
    params := d.params.map boxP
    value := match d.value with
      | .code b => .code (boxC [] b)
      | e => e }

/-! ## The declarations that the root reaches -/

/-- The name that a value refers to. -/
def refV : LetValue .impure → List Name
  | .fap f _ _ => [f]
  | .pap f _ _ => [f]
  | _ => []

mutual
/-- The names that code refers to. -/
def refsC : Code .impure → List Name
  | .let d k => refV d.value ++ refsC k
  | .jp (.mk _ _ _ _ v) k => refsC v ++ refsC k
  | .cases (.mk _ _ _ alts) => refsAs alts
  | .uset _ _ _ k _ => refsC k
  | .sset _ _ _ _ _ k _ => refsC k
  | _ => []

def refsAs : Array (Alt .impure) → List Name
  | ⟨l⟩ => refsAl l

def refsAl : List (Alt .impure) → List Name
  | [] => []
  | a :: l => refsA a ++ refsAl l

def refsA : Alt .impure → List Name
  | .alt _ _ c _ => refsC c
  | .ctorAlt _ c _ => refsC c
  | .default c => refsC c
end

/-- The names that a declaration refers to. -/
def refsD (d : Decl .impure) : List Name :=
  match d.value with
  | .code b => refsC b
  | .extern _ => []

/-- The names reached from a list, by steps. -/
def reachGo (ds : Array (Decl .impure)) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, f :: fs =>
    if seen.contains f then reachGo ds n seen fs
    else reachGo ds n (f :: seen) (((ds.find? (·.name == f)).elim [] refsD) ++ fs)

/-- The names that the root reaches, itself included. -/
def reach (ds : Array (Decl .impure)) (root : Name) : List Name :=
  reachGo ds (ds.foldl (fun n d => n + (refsD d).length + 1) 2) [] [root]

/-- The declarations with a name in `S` refer to names in `S` only. -/
def closedB (ds : Array (Decl .impure)) (S : List Name) : Bool :=
  ds.all fun d => !S.contains d.name || (refsD d).all S.contains

/-! ## The entry -/

/-- What `passB.main` computes from the root: its value; that value read as a unary number (tags 0 and 1); or the value of
`pg_main_apply`, a function on numbers, at `n`. -/
inductive Res where
  | value
  | unary
  | apply (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What `lean-ir` names its entry: it applies the closure `pg_main` to one argument. -/
def applyName : Name := `pg_main_apply

/-- The declaration whose value `lean-ir` speaks about. -/
def pgMain : Name := `pg_main

/-- The reader of unary numbers. -/
def toNatName : Name := `LP.toNat

/-- The root of a program: `pg_main` for a file of `lean-ir`, whose entry is `pg_main_apply`; else the entry. For `.apply n` it is
`pg_main_apply`, whatever the entry is. -/
def Prog.root (p : Prog) : Res → Name
  | .apply _ => applyName
  | _ => if p.entry == applyName then pgMain else p.entry

def v0 : FVarId := vId 0
def v1 : FVarId := vId 1
def v2 : FVarId := vId 2
def v3 : FVarId := vId 3
def v4 : FVarId := vId 4

/-- `let x : tobj := v; k`. -/
def letO (x : FVarId) (v : LetValue .impure) (k : Code .impure) : Code .impure := .let (mkLet x tobj v) k

/-- An alternative for the tag `c` with `n` fields. -/
def tagAlt (s : Name) (c n : Nat) (k : Code .impure) : Alt .impure :=
  .ctorAlt { name := s, cidx := c, size := n, usize := 0, ssize := 0 } k

/-- `LP.toNat x`: `0` for the tag 0, `LP.toNat (field 0 of x) + 1` for the tag 1. -/
def toNatBody : Code .impure :=
  .cases ⟨`passB, tobj, v0, #[
    tagAlt `O 0 0 (letO v1 (.lit (.nat 0)) (.return v1)),
    tagAlt `S 1 1 (letO v1 (.oproj 0 v0) (letO v2 (.fap toNatName #[.fvar v1]) (letO v3 (.lit (.nat 1))
      (letO v4 (.fap ``Nat.add #[.fvar v2, .fvar v3]) (.return v4)))))]⟩

def toNatDecl : Decl .impure := mkDecl toNatName [mkParam v0 tobj] tobj toNatBody

/-- The declarations of the entry `passB.main`. -/
def mainOf (root : Name) : Res → List (Decl .impure)
  | .value => [mkDecl mainName [] tobj (letO v0 (.fap root #[]) (.return v0))]
  | .unary => [mkDecl mainName [] tobj (letO v0 (.fap root #[]) (letO v1 (.fap toNatName #[.fvar v0]) (.return v1))), toNatDecl]
  | .apply n => [mkDecl mainName [] tobj (letO v0 (.lit (.nat n)) (letO v1 (.fap root #[.fvar v0]) (.return v1)))]

/-- The number of arguments with which `passB.main` calls the root. -/
def Res.args : Res → Nat
  | .apply _ => 1
  | _ => 0

/-! ## The translation of a program -/

/-- The names of the declarations are not those of builtins (then both orders of lookup agree), nor the two names that
`toHyd` adds. -/
def namesOk (ds : Array (Decl .impure)) : E Unit :=
  match ds.find? fun d => (natPrimsB d.name).isSome || d.name == mainName || d.name == toNatName with
  | some d => .error s!"a declaration has the reserved name {d.name}"
  | none => .ok ()

/-- The declarations that the root reaches, with boxes, and the entry. -/
def hydDecls (p : Prog) (r : Res) (S : List Name) : Array (Decl .impure) :=
  (p.decls.filter fun d => S.contains d.name).map boxDecl ++ (mainOf (p.root r) r).toArray

/-- **The translation.** It refuses a program in four cases: a reserved name (`namesOk`), a root without declaration, a root with
another number of parameters than `r` needs, and a computed set of names that is not closed. -/
def toHyd (p : Prog) (r : Res) : E (Array (Decl .impure)) := do
  namesOk p.decls
  match p.decls.find? (·.name == p.root r) with
  | none => .error s!"no declaration {p.root r}"
  | some d =>
    if d.params.size = r.args then
      let S := reach p.decls (p.root r)
      if S.contains (p.root r) && closedB p.decls S then .ok (hydDecls p r S)
      else .error "the names that the program reaches were not found"
    else .error s!"{p.root r} has {d.params.size} parameters, not {r.args}"

end Middle.LPure.Link
