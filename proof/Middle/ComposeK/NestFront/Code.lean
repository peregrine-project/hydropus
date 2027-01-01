import Middle.ComposeK.NestFront.Test

/-!
# Opaque constants with code that Lean runs

In Lean's logic a `partial` function `f` is an opaque constant: no equation of `f` is provable. Lean runs the function that the user wrote, which it
keeps as `f._unsafe_rec`. An opaque constant with `@[implemented_by g]` is the same with the code `g`. `codeView` is the view in which such a constant
is a definition with this code. So the program compiles, and **no theorem speaks about it**: the value of `f` in the logic is not that of the code.
The view is only for `Hydropus.compileNested`, never for the source of a theorem.

One rule makes the view. It has no list of names, and these stay opaque:

* a constant with an `unsafe` target, since `unsafe` is not part of the logic, and one that is `unsafe` itself;
* an `@[extern]` constant: its code is not Lean's.
-/

open Lean Erasure

namespace Middle.NestFront

/-- The code of a function as a λ: `fun x => v x` for a value that is no λ, of a type that Lean's kernel reduces to a function type
(`partial def loop : StateM Nat Unit := do …`). -/
def asLambda? (env : Environment) (type value : Lean.Expr) : Option Lean.Expr :=
  if value.isLambda then some value else
  match Lean.Kernel.whnf env {} type with
  | .ok (.forallE n t _ _) => some (.lam n t (.app value (.bvar 0)) .default)
  | _ => none

/-- The function that Lean's compiler made of the `partial` definition `f`, with a λ as its value. -/
def partialCode? (env : Environment) (f : Name) : Option DefinitionVal :=
  match env.find? (Compiler.mkUnsafeRecName f) with
  | some (.defnInfo u) => if u.safety == .partial then (asLambda? env u.type u.value).map fun v => { u with value := v } else none
  | _ => none

/-- The definition in the place of the opaque constant `o`. For a `partial` function its value stays the one of the logic, and the eraser reads the slot
`f._unsafe_rec`; otherwise its value is the target of `@[implemented_by]`. -/
def codeOf? (env : Environment) (v : EnvView) (o : OpaqueVal) : Option DefinitionVal :=
  let d (value : Lean.Expr) (all : List Name) : DefinitionVal :=
    { name := o.name, levelParams := o.levelParams, type := o.type, value, hints := .opaque, safety := .safe, all }
  if o.isUnsafe || v.isExtern o.name then none else
  match partialCode? env o.name with
  | some u =>
    let all := u.all.map fun m => (Compiler.isUnsafeRecName? m).getD m
    -- the block is one fixpoint, so each member needs its code
    if all.all fun m => (partialCode? env m).isSome then some (d o.value all) else none
  | none => match v.implementedBy? o.name with
    | some g => match env.find? g with
      | some (.defnInfo t) =>
        if t.safety == .safe && t.levelParams.length == o.levelParams.length then some (d (.const g (o.levelParams.map .param)) (.cons o.name .nil)) else none
      | _ => none
    | none => none

/-- `v` with the code of the opaque constants of `env`. -/
def codeView (env : Environment) (v : EnvView) : EnvView :=
  let code (n : Name) : Option DefinitionVal := match env.find? n with
    | some (.opaqueInfo o) => codeOf? env v o
    | _ => none
  { v with
    find? := fun n => match Compiler.isUnsafeRecName? n with
      | some f => if (code f).isSome then ((partialCode? env f).map .defnInfo <|> v.find? n) else v.find? n
      | none => match v.find? n with
        | some (.opaqueInfo o) => some (((code n).map .defnInfo).getD (.opaqueInfo o))
        | ci => ci
    implementedBy? := fun n => if (code n).isSome then none else v.implementedBy? n }

/-- The constants of `names` that are opaque in the logic and have their code in the view `v`. -/
def codeNames (env : Environment) (v : EnvView) (names : List Name) : List Name :=
  names.filter fun n => (env.find? n matches some (.opaqueInfo _)) && (v.find? n matches some (.defnInfo _))

end Middle.NestFront
