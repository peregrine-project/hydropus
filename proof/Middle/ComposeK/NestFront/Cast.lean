import Middle.Inline.Hyd.DriverFront

/-!
# Function types that only Lean's kernel computes

The eraser infers types with its own reduction (`Erasure.Pure.whnf`). This has the ι-rule of the recursors of one inductive type without indices, whose
induction hypotheses take no arguments. A type can be a function type by another recursion:

    inductive Fan | leaf (n : Nat) | node (f : Bool → Fan)
    def Fan.Ty : Fan → Type | .leaf _ => Nat | .node f => Nat → (f true).Ty

`castSource` writes such a type into the program: `g a` becomes `(fun (x : A → B) => x) g a`, where `A → B` is the reduct of the type of `g`. The new value is
equal to the old one by definition, and Lean's kernel checks it (`RCBDriver.checkVal`). `Hydropus.compileNested` does this where the eraser fails without it.
-/

open Lean Meta Erasure
open Middle.FrontProg.Closed (FrontSrc)

namespace Middle.NestFront

/-- `e`, where each function whose type is a function type by unfolding recursions only has this type written at it. -/
def castApps (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun e => do
    unless e.isApp do return .continue
    let mut f := e.getAppFn
    let mut ty ← inferType f
    for a in e.getAppArgs do
      unless ty.isForall do
        let small ← whnfR ty
        if small.isForall then ty := small else
          ty ← withTransparency .all <| whnf ty
          f := .app (.lam `f ty (.bvar 0) .default) f
      let .forallE _ _ b _ := ty | throwError "no function: {f}"
      f := .app f a
      ty := (b.instantiate1 a).headBeta
    return .done f)

/-- The source with `castApps` in the values of its definitions, in the bodies of its recursive functions, and in the main term. A value that Lean's kernel
does not accept, or that has no such place, stays. -/
def castSource (s : FrontSrc) : MetaM FrontSrc := do
  let mut vals : Std.HashMap Name Lean.Expr := {}
  for n in s.names.flatMap fun n => [n, Compiler.mkUnsafeRecName n] do
    let some (.defnInfo d) := s.view.find? n | continue
    if n matches .str _ "casesOn" then continue
    let v := renameUnsafeRec d.value
    let v' ← try castApps v catch _ => pure v
    if v' == v then continue
    if ← RCBDriver.checkVal s.view n v' then vals := vals.insert n v'
  let e ← castApps s.e
  let e := if ← kernelDefEq List.nil List.nil s.e e `main then e else s.e
  let view : EnvView := { s.view with find? := fun n => match s.view.find? n, vals[n]? with
    | some (.defnInfo d), some v => some (.defnInfo { d with value := v })
    | ci, _ => ci }
  return { s with view, e, names := s.names ++ (RCBDriver.srcNames view e).filter fun n => !s.names.contains n }

end Middle.NestFront
