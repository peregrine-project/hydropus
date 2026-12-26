import Front.Lcnf.CheckSweep

/-!
# A source environment with pre-definitions only where they are used saturated

`SrcEval` erases a definition by structural recursion through its compiled pre-definition when the
evaluation environment gives one (`EvalEnv.recPre?`, rule `deltaRec`). The rule applies to the
constant applied to as many arguments as the pre-definition has leading λs; such a constant has no
δ (`EvalEnv.unfold?` excludes it), so the constant applied to fewer arguments has no value at all.
`Nat.add` in `instAddNat := Add.mk Nat Nat.add` is such an occurrence: under the environment of the
LCNF census (`recPreOf`: every `_unsafe_rec` of the closure) every use of `+` on `Nat` through the
instance has no kernel value, and so does every program that uses one.

`recPreSat decls` keeps the pre-definition of a declaration only if every occurrence of the
declaration in what the evaluation reads (the pre-definitions, and the values of the declarations
without one) is the head of a spine with at least as many arguments as the pre-definition has
leading λs; the others unfold to their kernel definitions (a `brecOn` over the
recursor, evaluated by `SrcEval.recIota`, `Init/EvalRI.lean`). Which pre-definitions the
environment gives is a parameter of the source semantics (the field `recPre` of `LcnfSrc`); every
theorem of the LCNF front holds for each choice.
-/

open Lean

namespace LcnfProof.Init

/-- The constants of `e` (among those with an arity in `ar`) that occur applied to fewer arguments
than their arity. Types of binders are not read (the evaluation does not enter them). -/
partial def unsatIn (ar : Name → Option Nat) : Expr → List Name
  | e@(.app ..) =>
    let as := e.getAppArgs
    let here := match e.getAppFn with
      | .const c _ => match ar c with
        | some k => if as.size < k then [c] else []
        | none => []
      | f => unsatIn ar f
    here ++ as.toList.flatMap (unsatIn ar)
  | .const c _ => match ar c with
    | some k => if 0 < k then [c] else []
    | none => []
  | .lam _ _ b _ => unsatIn ar b
  | .letE _ _ v b _ => unsatIn ar v ++ unsatIn ar b
  | .mdata _ b => unsatIn ar b
  | .proj _ _ b => unsatIn ar b
  | _ => []

/-- The constants occurring unsaturated in what the evaluation reads under the pre-definitions
`rp`: the pre-definition of a declaration that has one, the value of one that has none. -/
def unsatUnder (decls : List ConstantInfo) (rp : ConstantInfo → Option Expr) : List Name :=
  let ar : Name → Option Nat := fun c => match EraseProof.findDecl decls c with
    | some ci => (rp ci).map EraseProof.lamArity
    | none => none
  decls.flatMap fun ci => match rp ci with
    | some pre => unsatIn ar pre
    | none => match ci.value? (allowOpaque := true) with
      | some v => unsatIn ar v
      | none => []

/-- The pre-definitions `rp`, except for declarations that occur unsaturated in what the
evaluation reads (`unsatUnder`); dropping a pre-definition makes the evaluation read the value
instead, so the exclusion is iterated (three rounds). -/
def recPreSatOf (decls : List ConstantInfo) (rp : ConstantInfo → Option Expr) :
    ConstantInfo → Option Expr :=
  let r1 := unsatUnder decls rp
  let rp1 : ConstantInfo → Option Expr := fun ci => if r1.contains ci.name then none else rp ci
  let r2 := r1 ++ unsatUnder decls rp1
  let rp2 : ConstantInfo → Option Expr := fun ci => if r2.contains ci.name then none else rp ci
  let r3 := r2 ++ unsatUnder decls rp2
  fun ci => if r3.contains ci.name then none else rp ci

/-- The pre-definitions of `decls` (`recPreOf`), except for declarations that occur unsaturated in
a value of `decls`. -/
def recPreSat (decls : List ConstantInfo) : ConstantInfo → Option Expr :=
  recPreSatOf decls (Front.Lcnf.Check.recPreOf decls)

end LcnfProof.Init
