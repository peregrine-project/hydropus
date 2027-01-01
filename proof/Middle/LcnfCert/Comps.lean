import LcnfProof.Checked

/-!
# The LCNF components of a program in the form of the front's theorem

The theorem of the front `.compiler` speaks about the LCNF program that it gets, and compiles that program. So a change of names or of erased
annotations before it needs no proof: `lcnfCheckT` checks the changed program, and the comparison relates it to the kernel term.

* `propArgs`: the type arguments of constructors and calls and the types of fields in the form in which the typed check compares them.
* `ownNames`: the semantics of LCNF gives the names of `builtinNames` their meaning as operations on numbers. A function of this name that has code
  (Lean's compiler may treat such a function like any other) gets another name, so that the program is about its code.
-/

open Lean Lean.Compiler.LCNF
open Erasure.FromLCNF (Component)

set_option autoImplicit false

namespace LcnfGen.Expand

local notation "[]" => List.nil

/-- The code with other names for the functions it calls. -/
partial def mapCalls (r : Name → Name) : Code .pure → Code .pure
  | .let d k => .let (match d.value with
      | .const g us as => { d with value := .const (r g) us as }
      | _ => d) (mapCalls r k)
  | .fun d k _ => .fun ⟨d.fvarId, d.binderName, d.params, d.type, mapCalls r d.value⟩ (mapCalls r k)
  | .jp d k => .jp ⟨d.fvarId, d.binderName, d.params, d.type, mapCalls r d.value⟩ (mapCalls r k)
  | .cases c => .cases ⟨c.typeName, c.resultType, c.discr, c.alts.map fun a => match a with
      | .alt n ps k _ => .alt n ps (mapCalls r k)
      | .default k => .default (mapCalls r k)⟩
  | c => c

/-- Functions with code and the name `f` of an operation of the semantics are called `f._at_.code`; the search for a certificate reads `f` from it
(`Search.baseName`). -/
def ownNames (comps : List Component) : List Component :=
  let own := comps.flatten.filterMap fun (n, d?) => if LcnfProof.builtinNames.contains n && d?.isSome then some n else none
  if own.isEmpty then comps else
  let r (n : Name) : Name := if own.contains n then .str (.str n "_at_") "code" else n
  comps.map (·.map fun (n, d?) => (r n, d?.map fun d =>
    { d with name := r d.name, value := match d.value with | .code c => .code (mapCalls r c) | v => v }))

/-- A type argument of a constructor, as the typed check reads the annotations. In the type `α × PUnit` it takes `PUnit : Sort u`, which may be
a proposition, for an unknown type (`Typed.tyArg`); the type argument `PUnit` of `Prod.mk` alone it takes for `PUnit`, and then the pair does
not have its type. Every `for` loop has such a state. So here the argument is an unknown type as well. Its value is erased. -/
def propArg (env : Environment) (a : Arg .pure) : Arg .pure := match a with
  | .type t _ => match t.getAppFn with
    | .const n _ => match env.find? n with
      | some (.inductInfo iv) => if Erasure.FromLCNF.mayBeProp iv then .type (.const ``lcErased []) else a
      | _ => a
    | _ => a
  | _ => a

/-- Which fields of a constructor have a parameter of the inductive type as their type. -/
def paramFields (env : Environment) (c : Name) : List Bool := match env.find? c with
  | some (.ctorInfo cv) => (go cv.type).drop cv.numParams
  | _ => []
where
  go : Lean.Expr → List Bool
    | .forallE _ t b _ => (t matches .bvar _) :: go b
    | .mdata _ e => go e
    | _ => []

/-- `propArg` for the fields of an alternative: the field `α` of `α × β` at `PUnit` has an unknown type too. -/
def propFields (env : Environment) (c : Name) (ps : Array (Param .pure)) : Array (Param .pure) :=
  (ps.toList.zip (paramFields env c ++ List.replicate ps.size false)).toArray.map fun (p, b) =>
    if b then match propArg env (.type p.type) with
      | .type t _ => ⟨p.fvarId, p.binderName, t, p.borrow⟩
      | _ => p
    else p

/-- The parameters that are types. -/
def typeParams (ps : Array (Param .pure)) (ts : List FVarId) : List FVarId :=
  ps.foldl (fun s p => if p.type.isSort then p.fvarId :: s else s) ts

/-- The annotations in the form that the typed check compares: `propArg` at every constructor, `propFields` at every alternative; and a type
parameter as an argument is a type (`ts`), not a variable: a polymorphic loop passes its `α` on as a variable, and the check then takes it for
unknown. -/
partial def propArgs (env : Environment) (ts : List FVarId) : Code .pure → Code .pure
  | .let d k => .let (match d.value with
      | .const g us as =>
        let as := as.map fun a => match a with | .fvar x => if ts.contains x then .type (.fvar x) else a | a => a
        { d with value := .const g us (if env.isConstructor g then as.map (propArg env) else as) }
      | _ => d) (propArgs env ts k)
  | .fun d k _ => .fun ⟨d.fvarId, d.binderName, d.params, d.type, propArgs env (typeParams d.params ts) d.value⟩ (propArgs env ts k)
  | .jp d k => .jp ⟨d.fvarId, d.binderName, d.params, d.type, propArgs env (typeParams d.params ts) d.value⟩ (propArgs env ts k)
  | .cases c => .cases ⟨c.typeName, c.resultType, c.discr, c.alts.map fun a => match a with
      | .alt n ps k _ => .alt n (propFields env n ps) (propArgs env ts k)
      | .default k => .default (propArgs env ts k)⟩
  | c => c

/-- `propArgs` in the declarations of a component. -/
def propComp (env : Environment) (c : Component) : Component := c.map fun (n, d?) =>
  (n, d?.map fun d => { d with value := match d.value with | .code b => .code (propArgs env (typeParams d.params []) b) | v => v })

end LcnfGen.Expand
