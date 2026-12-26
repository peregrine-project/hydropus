import LeanToLambdaBox.Nested.Clone

/-!
# The translated closure as Lean declarations

`toLeanDecls` renders the translated closure `P'` as `Lean.ConstantInfo`s (binder names `x`,
default binder information), the input of `#erase`'s pure path. Trusted glue, the inverse
direction of `ofConst`/`ofExpr` (`Convert.lean`, `Clone.lean`).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name ConstantInfo)

def toLevel : XLevel → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLevel l)
  | .max a b => .max (toLevel a) (toLevel b)
  | .imax a b => .imax (toLevel a) (toLevel b)
  | .param n => .param n

def toLeanExpr : X → Lean.Expr
  | .bvar i => .bvar i
  | .sort l => .sort (toLevel l)
  | .const n ls => .const n (ls.map toLevel)
  | .app f a => .app (toLeanExpr f) (toLeanExpr a)
  | .lam t b => .lam `x (toLeanExpr t) (toLeanExpr b) .default
  | .forallE t b => .forallE `x (toLeanExpr t) (toLeanExpr b) .default
  | .letE t v b => .letE `x (toLeanExpr t) (toLeanExpr v) (toLeanExpr b) false
  | .proj s i e => .proj s i (toLeanExpr e)
  | .natLit n => .lit (.natVal n)
  | .stringLit s => .lit (.strVal s)

def XInd.toLean (v : XInd) : ConstantInfo :=
  .inductInfo {
    name := v.name, levelParams := v.levelParams, type := toLeanExpr v.type,
    numParams := v.numParams, numIndices := v.numIndices, all := v.all, ctors := v.ctors,
    numNested := v.numNested, isRec := false, isUnsafe := false, isReflexive := false }

def XCtor.toLean (v : XCtor) : ConstantInfo :=
  .ctorInfo {
    name := v.name, levelParams := v.levelParams, type := toLeanExpr v.type,
    induct := v.induct, cidx := v.cidx, numParams := v.numParams, numFields := v.numFields,
    isUnsafe := false }

def XRec.toLean (v : XRec) : ConstantInfo :=
  .recInfo {
    name := v.name, levelParams := v.levelParams, type := toLeanExpr v.type,
    all := v.all, numParams := v.numParams, numIndices := v.numIndices,
    numMotives := v.numMotives, numMinors := v.numMinors,
    rules := v.rules.map fun r => { ctor := r.ctor, nfields := r.nfields, rhs := toLeanExpr r.rhs },
    k := v.k, isUnsafe := false }

def XConst.toLean (c : XConst) : Option ConstantInfo :=
  let ty := toLeanExpr c.type
  match c.kind, c.value? with
  | .defn, some v => some (.defnInfo {
      name := c.name, levelParams := c.levelParams, type := ty,
      value := toLeanExpr v, hints := .abbrev, safety := .safe, all := [c.name] })
  | .thm, some v => some (.thmInfo {
      name := c.name, levelParams := c.levelParams, type := ty,
      value := toLeanExpr v, all := [c.name] })
  | .opaq, some v => some (.opaqueInfo {
      name := c.name, levelParams := c.levelParams, type := ty,
      value := toLeanExpr v, isUnsafe := false, all := [c.name] })
  | .ax, _ => some (.axiomInfo {
      name := c.name, levelParams := c.levelParams, type := ty, isUnsafe := false })
  | .quot k, _ => some (.quotInfo {
      name := c.name, levelParams := c.levelParams, type := ty,
      kind := match k with | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind })
  | .induct v, _ => some v.toLean
  | .ctor v, _ => some v.toLean
  | .recursor v, _ => some v.toLean
  | _, _ => none

/-- The translated closure as Lean declarations (oldest first). -/
def toLeanDecls (P' : List XItem) : List ConstantInfo :=
  P'.flatMap fun
    | .const c => c.toLean.toList
    | .block o => o.types.map XInd.toLean ++ o.ctors.map XCtor.toLean ++ o.recs.map XRec.toLean

end LeanToLambdaBox.Nested
