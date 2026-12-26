import LeanToLambdaBox.Erasure
import LeanToLambdaBox.Erasure.Collect

/-!
# Recursors whose induction hypotheses may precede a field

The Boolean conditions under which the fragment test admits a recursor whose induction hypotheses
may precede a field; this case is called route 6. There are three conditions:

* the shape of the block, `recShapeGenE`: no indices, elimination into every sort, and induction
  hypotheses without arguments, at any field position;
* `noRecCtorE`: every member of the block has a constructor without induction hypotheses;
* `ctorSortFieldsE`: the Lean type of every ordinary field is in the inhabited class
  `leanFieldInhE`, is the sort of a parameter, or is the type of a closed constant of the program.

`declExclusion` calls the first two and `collectDeps` calls `route6ViewE`, which checks the third on
the closure. This file contains definitions only. Reference: none (MetaRocq has no recursors).
-/

open Lean

namespace Erasure

/-- The body of a type under exactly its first `k` `Π`-binders. -/
def peelForallsE : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, e => (peelForallsE k e).bind fun e => if e.isForall then some e.bindingBody! else none

/-- The number of fields of the constructor named `c` in `P` (`0` when `c` is not a constructor
of `P`). -/
def ctorNumFieldsE (P : List ConstantInfo) (c : Name) : Nat :=
  match findConst P c with
  | some (.ctorInfo cv) => cv.numFields
  | _ => 0

/-- The block shape of route 6: a block without indices that eliminates into every sort, whose
induction hypotheses take no arguments (at any field position). -/
def recShapeGenE (r : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) : Bool :=
  ivs.length == r.all.length && r.numIndices == 0 &&
    ivs.all (fun iv => iv.numIndices == 0 && r.levelParams.length != iv.levelParams.length) &&
      match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
      | some (_, minors) => minors.all fun mi => mi.ihs.all fun h => h.binders.isEmpty
      | none => false

/-- Every inductive of `ivs` has a constructor in `cvs` whose minor premise has no induction
hypotheses. -/
def noRecCtorE (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) : Bool :=
  match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | some (_, minors) => ivs.all fun iv => (List.range cvs.length).any fun k =>
      match cvs[k]?, minors[k]? with
      | some cv, some mi => cv.induct == iv.name && mi.ihs.isEmpty
      | _, _ => false
  | none => false

/-- The head constant, its levels and the arguments of an application spine. -/
def constSpineE? : Lean.Expr → Option (Name × List Level × List Lean.Expr)
  | .const I us => some (I, us, [])
  | .app f a => (constSpineE? f).map fun r => (r.1, r.2.1, r.2.2 ++ [a])
  | _ => none

/-- The inductive type named `I` is in the program, has `nargs` parameters and no indices, and
has a constructor without fields. -/
def indInhE (P : List ConstantInfo) (I : Name) (nargs : Nat) : Bool :=
  match findConst P I with
  | some (.inductInfo iv) =>
    nargs == iv.numParams && iv.numIndices == 0 && iv.ctors.any fun cn =>
      match findConst P cn with
      | some (.ctorInfo cv) => cv.numFields == 0
      | _ => false
  | _ => false

/-- The Lean type `A` is `Sort 0`, `Sort (u + 1)`, or an inductive type accepted by `indInhE`
applied to its parameters. -/
def leanBaseInhE (P : List ConstantInfo) (A : Lean.Expr) : Bool :=
  match A with
  | .sort .zero => true
  | .sort (.succ _) => true
  | A =>
    match constSpineE? A with
    | some (I, _, as) => indInhE P I as.length
    | none => false

/-- The constructors of an inductive type of `P` (none when the name is not one). -/
def indCtorsE (P : List ConstantInfo) (n : Name) : List Name :=
  match findConst P n with
  | some (.inductInfo jv) => jv.ctors
  | _ => []

/-- The constructors of the members of `iv`'s block, in the order of `iv.all`. -/
def blockCtorsE (P : List ConstantInfo) (iv : InductiveVal) : List Name :=
  iv.all.flatMap (indCtorsE P)

/-- The number of constructors of the members of `iv`'s block before `iv`. -/
def blockOffE (P : List ConstantInfo) (iv : InductiveVal) : Nat :=
  ((iv.all.take (iv.all.idxOf iv.name)).map fun n => (indCtorsE P n).length).sum

/-- A constructor without recursive fields of an inductive type of a block without indices. -/
def ctorNoRecLME (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Bool :=
  (iv.all.all fun n =>
    match findConst P n with
    | some (.inductInfo jv) => jv.numIndices == 0 && jv.ctors.all fun c =>
        match findConst P c with
        | some (.ctorInfo _) => true
        | _ => false
    | _ => false) &&
    match findConst P (mkRecName iv.name) with
    | some (.recInfo rv) =>
      match recShape rv.numParams rv.numMotives rv.type ((blockCtorsE P iv).map (ctorNumFieldsE P)) with
      | some (_, minors) =>
        match minors[blockOffE P iv + k]? with
        | some mi => mi.ihs.isEmpty
        | none => false
      | none => false
    | _ => false

/-- The decision of `CtorNoRecL`. -/
def ctorNoRecLE (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Bool :=
  decide (iv.all = [iv.name]) && iv.numIndices == 0 &&
    (iv.ctors.all fun c =>
      match findConst P c with
      | some (.ctorInfo _) => true
      | _ => false) &&
    match findConst P (mkRecName iv.name) with
    | some (.recInfo rv) =>
      match recShape rv.numParams rv.numMotives rv.type (iv.ctors.map (ctorNumFieldsE P)) with
      | some (_, minors) =>
        match minors[k]? with
        | some mi => mi.ihs.isEmpty
        | none => false
      | none => false
    | _ => false

/-- The codomain of a function type (the type itself when it is not one). -/
def piTargetE : Lean.Expr → Lean.Expr
  | .forallE _ _ b _ => piTargetE b
  | A => A

/-- The field type `A'` of field `f` of a constructor with `np` parameters is the bound variable
of a parameter whose argument in `as` the test `rec` accepts. -/
def paramFieldE (rec : Lean.Expr → Bool) (as : List Lean.Expr) (np f : Nat) (A' : Lean.Expr) :
    Bool :=
  match A' with
  | .bvar i =>
    decide (f ≤ i) && decide (i < f + np) &&
      match as[np - 1 - (i - f)]? with
      | some a => rec a
      | none => false
  | _ => false

/-- The Lean type `A` is an inductive type of the program without indices (alone in its block,
`ctorNoRecLE`, or in a block of inductive types without indices, `ctorNoRecLME`), applied to its parameters,
with a constructor without recursive fields and with distinct universe parameters each of whose field types `rec` accepts
or is the type of a parameter whose argument `rec` accepts (`paramFieldE`). -/
def nestedInhE (P : List ConstantInfo) (rec : Lean.Expr → Bool) (A : Lean.Expr) : Bool :=
  match constSpineE? A with
  | some (I, _, as) =>
    match findConst P I with
    | some (.inductInfo iv) =>
      as.length == iv.numParams && (List.range iv.ctors.length).any fun k =>
        match iv.ctors[k]? with
        | some cn =>
          match findConst P cn with
          | some (.ctorInfo cv) =>
            decide cv.levelParams.Nodup && (ctorNoRecLE P iv k || ctorNoRecLME P iv k) &&
              (List.range cv.numFields).all fun f =>
                match peelForallsE (cv.numParams + f) cv.type with
                | some (.forallE _ A' _ _) => rec A' || paramFieldE rec as cv.numParams f A'
                | _ => false
          | _ => false
        | none => false
    | _ => false
  | none => false

/-- The Lean type `A` is a definition of the program whose value `rec` accepts. -/
def abbrInhE (P : List ConstantInfo) (rec : Lean.Expr → Bool) (A : Lean.Expr) : Bool :=
  match A with
  | .const d _ =>
    match findConst P d with
    | some (.defnInfo dv) => rec dv.value
    | _ => false
  | _ => false

/-- The Lean type `A` is in `LeanFieldInh`: the codomain of `A` (`piTargetE`) is accepted by
`leanBaseInhE`, or by `nestedInhE` or `abbrInhE` with the test at a smaller fuel on the fields
or on the value. -/
def leanFieldInhE (P : List ConstantInfo) : Nat → Lean.Expr → Bool
  | 0, A => leanBaseInhE P (piTargetE A)
  | fuel + 1, A =>
    leanBaseInhE P (piTargetE A) || nestedInhE P (leanFieldInhE P fuel) (piTargetE A) ||
      abbrInhE P (leanFieldInhE P fuel) (piTargetE A)

/-- Structural equality of universe levels (`Level.beq` is opaque). -/
def levelEqE : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqE a b
  | .max a b, .max c d => levelEqE a c && levelEqE b d
  | .imax a b, .imax c d => levelEqE a c && levelEqE b d
  | .param n, .param m => decide (n = m)
  | .mvar n, .mvar m => decide (n.name = m.name)
  | _, _ => false

/-- The Lean type `A` is a sort `Sort u` that is also the type of a parameter binder of the
constructor `cv`. -/
def paramSortE (cv : ConstructorVal) (A : Expr) : Bool :=
  match A with
  | .sort u => (List.range cv.numParams).any fun q =>
      match peelForallsE q cv.type with
      | some (.forallE _ (.sort u') _ _) => levelEqE u' u
      | _ => false
  | _ => false

/-- Structural equality of lists of universe levels (`levelEqE` pointwise). -/
def levelsEqE : List Level → List Level → Bool
  | [], [] => true
  | u :: us, v :: vs => levelEqE u v && levelsEqE us vs
  | _, _ => false

/-- Equality of binder annotations, by cases. -/
def binderInfoEqE : BinderInfo → BinderInfo → Bool
  | .default, .default | .implicit, .implicit | .strictImplicit, .strictImplicit
  | .instImplicit, .instImplicit => true
  | _, _ => false

/-- Equality of literals, by cases. -/
def literalEqE : Literal → Literal → Bool
  | .natVal n, .natVal m => decide (n = m)
  | .strVal a, .strVal b => decide (a = b)
  | _, _ => false

/-- Structural equality of Lean expressions without free variables, metavariables or metadata
(`false` there; `BEq Expr` is the opaque `Expr.eqv`). -/
def exprEqE : Expr → Expr → Bool
  | .bvar i, .bvar j => decide (i = j)
  | .sort u, .sort v => levelEqE u v
  | .const c us, .const d vs => decide (c = d) && levelsEqE us vs
  | .app f a, .app g b => exprEqE f g && exprEqE a b
  | .lam x t b bi, .lam y t' b' bi' =>
    decide (x = y) && binderInfoEqE bi bi' && exprEqE t t' && exprEqE b b'
  | .forallE x t b bi, .forallE y t' b' bi' =>
    decide (x = y) && binderInfoEqE bi bi' && exprEqE t t' && exprEqE b b'
  | .letE x t v b nd, .letE y t' v' b' nd' =>
    decide (x = y) && decide (nd = nd') && exprEqE t t' && exprEqE v v' && exprEqE b b'
  | .lit l, .lit l' => literalEqE l l'
  | .proj S i e, .proj S' i' e' => decide (S = S') && decide (i = i') && exprEqE e e'
  | _, _ => false

/-- **The Lean type `A` is the type of a closed constant of the program** with the constructor's
universe parameters: some declaration of `P`, found under its own name, has type `A` and the
universe parameters of `cv`. -/
def closedConstE (P : List ConstantInfo) (cv : ConstructorVal) (A : Expr) : Bool :=
  P.any fun ci =>
    match findConst P ci.name with
    | some ci' => exprEqE ci'.type A && decide (ci'.levelParams = cv.levelParams)
    | none => false

/-- The number of subterms of a term, itself included. `mdata` nodes and projections count as one
node over their argument. -/
def subtermCountE : Expr → Nat
  | .app f a => subtermCountE f + subtermCountE a + 1
  | .lam _ t b _ => subtermCountE t + subtermCountE b + 1
  | .forallE _ t b _ => subtermCountE t + subtermCountE b + 1
  | .letE _ t v b _ => subtermCountE t + subtermCountE v + subtermCountE b + 1
  | .mdata _ b => subtermCountE b + 1
  | .proj _ _ b => subtermCountE b + 1
  | _ => 1

/-- The number of subterms of a declaration's type and, for a definition, of its value. -/
def declTermCountE (ci : ConstantInfo) : Nat :=
  subtermCountE ci.type +
    match ci with
    | .defnInfo dv => subtermCountE dv.value
    | _ => 0

/-- **The fuel of route 6's field decision**: the number of subterms of the field type `A`, of the
types of `P`'s declarations and of its definitions' values. -/
def fieldFuelE (P : List ConstantInfo) (A : Expr) : Nat :=
  subtermCountE A + (P.map declTermCountE).sum

/-- The binder of field `f` of a constructor's Lean type is in `LeanFieldInh` (`leanFieldInhE`,
first with the length of the program as fuel, then with the larger fuel `fieldFuelE`, which is
computed only when the first test fails), the sort of a parameter (`paramSortE`) or the type of a
closed constant of the program (`closedConstE`). -/
def sortFieldE (P : List ConstantInfo) (cv : ConstructorVal) (f : Nat) : Bool :=
  match peelForallsE (cv.numParams + f) cv.type with
  | some (.forallE _ A _ _) =>
    leanFieldInhE P P.length A || leanFieldInhE P (fieldFuelE P A) A || paramSortE cv A ||
      closedConstE P cv A
  | _ => false

/-- The check of one constructor against its minor. -/
def ctorSortE (P : List ConstantInfo) (cv : ConstructorVal) (mi : RecMinor) : Bool :=
  decide cv.levelParams.Nodup &&
    (List.range cv.numFields).all fun f => mi.ihs.any (·.field == f) || sortFieldE P cv f

/-- **The check of the field types of a block**: `ctorSortE` holds of every constructor of the
block's inductive types that is declared in `P`, with its minor premise. It is `true` when the
recursor's type does not have the expected shape (`recShape`). -/
def ctorSortFieldsE (P : List ConstantInfo) (rv : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Bool :=
  match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | none => true
  | some (_, minors) =>
    (List.range ivs.length).all fun j =>
      match ivs[j]? with
      | none => true
      | some iv =>
        (List.range iv.ctors.length).all fun k =>
          match iv.ctors[k]? with
          | none => true
          | some cn =>
            match findConst P cn with
            | some (.ctorInfo cv) =>
              match minors[((ivs.take j).map (·.ctors.length)).sum + k]? with
              | none => true
              | some mi => ctorSortE P cv mi
            | _ => true

/-- The inductive type declared under a name. -/
def indOfE (decls : List ConstantInfo) (t : Name) : Option InductiveVal :=
  match findConst decls t with
  | some (.inductInfo iv) => some iv
  | _ => none

/-- The constructor declared under a name. -/
def ctorOfE (decls : List ConstantInfo) (c : Name) : Option ConstructorVal :=
  match findConst decls c with
  | some (.ctorInfo cv) => some cv
  | _ => none

/-- The inductive types of a recursor's block and their constructors, in order, read from a list
of declarations; `none` if one of them is not declared there. -/
def recBlockE (decls : List ConstantInfo) (rv : RecursorVal) :
    Option (List InductiveVal × List ConstructorVal) := do
  let ivs ← rv.all.mapM (indOfE decls)
  let cvs ← (ivs.flatMap (·.ctors)).mapM (ctorOfE decls)
  pure (ivs, cvs)

/-- **Route 6's condition on a closure**: every recursor of `decls` that the test `old` does not
admit and that is in route 6's shape (`recShapeGenE`, `noRecCtorE`) has its block's ordinary
field types in the inhabited class (`ctorSortFieldsE decls`). `collectDeps` uses the variant
`route6ViewE`, with `old` the three other shapes of the fragment test (`oldShapesE`). -/
def route6ClosureE (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool)
    (decls : List ConstantInfo) : Bool :=
  decls.all fun ci =>
    match ci with
    | .recInfo rv =>
      match recBlockE decls rv with
      | some (ivs, cvs) =>
        old rv ivs cvs || !(recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs) ||
          ctorSortFieldsE decls rv ivs cvs
      | none => true
    | _ => true

/-- The recursors, found through the view, of the inductive types of `decls`. -/
def viewRecsE (view : EnvView) (decls : List ConstantInfo) : List ConstantInfo :=
  decls.filterMap fun ci =>
    match ci with
    | .inductInfo iv =>
      match view.find? (mkRecName iv.name) with
      | some (.recInfo rv) => some (.recInfo rv)
      | _ => none
    | _ => none

/-- **Route 6's condition on a closure, with the view's recursors**: `route6ClosureE` with the
field condition `ctorSortFieldsE` read on the closure extended by the recursors of its inductive
types found through the view (`viewRecsE`). The closure need not contain the recursor of a field's
inductive type, which the field condition reads: a field `Sum Bool Bool` reads `Sum.rec`, which a
closure that reads only `Sum`'s constructors lacks. -/
def route6ViewE (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool)
    (view : EnvView) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci =>
    match ci with
    | .recInfo rv =>
      match recBlockE decls rv with
      | some (ivs, cvs) =>
        old rv ivs cvs || !(recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs) ||
          ctorSortFieldsE (decls ++ viewRecsE view decls) rv ivs cvs
      | none => true
    | _ => true

end Erasure
