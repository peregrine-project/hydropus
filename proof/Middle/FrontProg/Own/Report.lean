import EraseProof.Machine.NV.FrontDef
import Middle.FrontProg.InstData
import Middle.FrontProg.EqDef

/-!
# Which recursive functions of a program go through `brecOn`

`#brecOn_report f`: the recursive definitions in the closure of `f` that the front erases through their
kernel value, since Lean gives no equation `eq_def` for them or the program uses them with too few arguments,
and the number of those that it erases through the body of the rule (`EqDef.lean`).

Counterpart: none.
-/

open Lean Meta Elab Command Erasure

namespace Middle.FrontProg.Own

/-- The view of an environment without a compiled body: every recursive definition goes through its kernel
value. -/
def kernelView (env : Environment) : EnvView := EqDef.viewWith env {}

/-- The view of the program `e` as `#fh_prog` makes it: the bodies of the rule for the closure of the machine
fragment test, without the bodies of the functions that the program uses with too few arguments. The second
component lists these functions, the third the recursive definitions without an equation. -/
def machineView (e : Lean.Expr) : MetaM (EnvView × List Name × List (Name × String)) := do
  let names (view : EnvView) : List Name :=
    match collectDepsMachine view Inst.cfgK e with | .ok d => d.map (·.name) | .error _ => []
  let b ← EqDef.closeBodies names
  let env ← getEnv
  let view := EqDef.viewWith env b.bodies
  let ns := names view
  let under := EqDef.unsaturated view Inst.cfgK ns (List.cons e List.nil)
  let bodies := under.foldl (fun m f => m.erase (Compiler.mkUnsafeRecName f)) b.bodies
  return (EqDef.viewWith env bodies, under, b.missing.toList.filter fun (m, _) => ns.contains m)

/-- The definitions of `decls` by structural recursion that `view` gives no compiled body for. -/
def throughBrecOn (view : EnvView) (decls : List ConstantInfo) : List Name :=
  decls.filterMap fun ci => match ci with
    | .defnInfo d =>
      if isStructuralRecursive ci && (preDef? view Inst.cfgK ci).isNone && !view.isExtern d.name then
        some d.name
      else none
    | _ => none

/-- `#brecOn_report f₁ f₂ …`, for functions `Nat → Nat`. -/
elab "#brecOn_report " fs:ident* : command => liftTermElabM do
  let mut msg : MessageData := m!""
  for f in fs do
    let n ← realizeGlobalConstNoOverload f
    let e : Lean.Expr := .app (.const n List.nil) (.lit (.natVal 1))
    let (view, under, missing) ← machineView e
    match collectDepsMachine view Inst.cfgK e with
    | .error err => msg := msg ++ m!"{n}: outside the fragment: {err.describe}\n"
    | .ok decls =>
      let bodies := decls.filter fun ci => (preDef? view Inst.cfgK ci).isSome
      msg := msg ++ m!"{n}: through brecOn {throughBrecOn view decls}, of these with too few arguments \
        {under}, without an equation {missing.map (·.1)}; bodies of the rule: {bodies.length}\n"
  logInfo msg

end Middle.FrontProg.Own
