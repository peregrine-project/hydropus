import Middle.LcnfCert.CsimpGen
import Middle.LcnfCert.Expand
import Middle.Inline.Hyd.DriverFront

/-!
# Functions that Lean compiles from other code than their definition

The compiled form of `Array.foldl`, `Array.map`, a loop over an array and others comes from an `unsafe` function (`@[implemented_by]`), and
some functions of `Array` are `@[extern]` and have no code. The theorem is about the definition in the logic. `logicProgram f` gives an LCNF
program from the definitions: for each function of that kind that `f` reaches, and for each definition between it and `f`, Lean compiles a copy
under another name (`c._logic`) without the attribute; then the copies get the old names back. The same for the functions below the `@[csimp]`
targets (`List.foldrTR` calls `Array.foldr`); the equation for the target is that of `CsimpGen.lean`. Nothing here is trusted: the program is
checked and related to the kernel term as any other. The kernel term is that of the user's `f`, and no equation is needed.

`cleanSource`: the source of the front, with two changes of the view.

* `autoParam P tac`, the type of an argument with a default proof, is `P` (Lean's kernel accepts each change by
  `rfl`). `Array.set` has such an argument, and the tactic is of the nested inductive type `Lean.Syntax`.
* A function with a copy counts as one without `@[implemented_by]`. The attribute occurs only in the fragment test of the front and not in the
  semantics: with the theorem the text computes the value by the definition. That the `unsafe` function computes the same is a promise of
  the author of the attribute, and nothing here uses it.
-/

open Lean Meta Erasure Middle.FrontProg.Closed Middle.Inline.Hyd
open Erasure.FromLCNF (Component)

set_option autoImplicit false

namespace LcnfGen.Logic

local notation "[]" => List.nil

abbrev Expr := Lean.Expr

def logicName (n : Name) : Name := n ++ `_logic

/-- The name without the parts `_logic`. -/
def oldName : Name → Name
  | .anonymous => .anonymous
  | .str p s => if s == "_logic" then oldName p else .str (oldName p) s
  | .num p i => .num (oldName p) i

/-- The name of the copy that a copy calls for `n`: that of `n`, or that of its `@[csimp]` target. -/
def copyOf (env : Environment) (m : NameSet) (n : Name) : Option Name :=
  if m.contains n then some (logicName n) else
  (CsimpGen.target? env n).bind fun t => if m.contains t then some (logicName t) else none

/-- The copy `c._logic` of a definition with the inline and specialisation attributes, compiled. `m`: the definitions with a copy. -/
def addLogic (c : Name) (m : NameSet) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "{c} is no definition"
  let new := logicName c
  let env ← getEnv
  let sub (v : Expr) : Expr := v.replace fun
    | .const n us => if n == c then some (.const new us) else (copyOf env m n).map (.const · us)
    | _ => none
  addDecl (.defnDecl { d with name := new, value := sub d.value, all := new :: [] })
  if let some (.defnInfo u) := (← getEnv).find? (Compiler.mkUnsafeRecName c) then
    let un := Compiler.mkUnsafeRecName new
    let v := (sub u.value).replace fun
      | .const n us => if n == u.name || n == new then some (.const un us) else none
      | _ => none
    addDecl (.mutualDefnDecl ({ u with name := un, value := v, all := un :: [] } :: []))
  let env ← getEnv
  if let some k := Compiler.getInlineAttribute? env c then
    match Compiler.setInlineAttribute env new k with
    | .ok env => setEnv env
    | .error e => throwError e
  if Compiler.hasSpecializeAttribute env c then
    Attribute.add new `specialize (← `(attr| specialize))
  if ← isInstance c then addInstance new .global (eval_prio default)
  setReducibilityStatus new (getReducibilityStatusCore env c)
  compileDecls #[new] false

/-- Has the definition compiled code of another origin? Not the generated functions on constructors. -/
def other (env : Environment) (n : Name) : Bool :=
  (Compiler.getImplementedBy? env n).isSome && !(n.getString! == "ctorIdx" || isCasesOnRecursor env n)

/-- **The LCNF program of `f` from the definitions in the logic**, and the functions with copies; `none` if there is nothing to do.
`ext`: the `@[extern]` functions that the program calls and for which there is no code. -/
def logicProgram (f : Name) (ext : List Name) : MetaM (Option (List Component × NameSet)) := do
  let env ← getEnv
  let mut m : NameSet := {}
  for c in CsimpGen.belowT env f do
    let some (.defnInfo d) := env.find? c | continue
    -- the compiler puts the `@[csimp]` target for it
    if c != f && !ext.contains c && (CsimpGen.target? env c).isSome then continue
    let uses (v : Expr) : Bool := v.getUsedConstants.any fun n => (copyOf env m n).isSome
    let pre := (env.find? (Compiler.mkUnsafeRecName c)).bind (·.value?)
    unless other env c || ext.contains c || uses d.value || (pre.map uses).getD false do continue
    -- an array function with a declaration of its own stays
    if Expand.arrNames.contains c then continue
    if ← isProp d.type then continue
    try
      addLogic c m
      m := m.insert c
    catch ex => if c == f then throw ex
  unless m.contains f do return none
  let comps ← FromLCNF.componentsOf .base {} (logicName f)
  return some (comps.map (·.map fun (n, d?) => (oldName n, d?.map renameDecl)), m)
where
  renameDecl (d : Lean.Compiler.LCNF.Decl .pure) : Lean.Compiler.LCNF.Decl .pure :=
    { d with name := oldName d.name, value := match d.value with | .code c => .code (renameCode c) | v => v }
  renameCode (c : Lean.Compiler.LCNF.Code .pure) : Lean.Compiler.LCNF.Code .pure := Expand.mapCalls oldName c

/-- A constant with another type; a recursor also without the tactics in its rules. -/
def withType (ty : Expr) : ConstantInfo → ConstantInfo
  | .axiomInfo c => .axiomInfo { c with type := ty }
  | .defnInfo c => .defnInfo { c with type := ty }
  | .thmInfo c => .thmInfo { c with type := ty }
  | .opaqueInfo c => .opaqueInfo { c with type := ty }
  | .quotInfo c => .quotInfo { c with type := ty }
  | .inductInfo c => .inductInfo { c with type := ty }
  | .ctorInfo c => .ctorInfo { c with type := ty }
  | .recInfo c => .recInfo { c with type := ty, rules := c.rules.map fun r => { r with rhs := RCBDriver.dropTactics r.rhs } }

/-- The view of the front for the program: see the head of the file. `orig` gives the original of a copy of `CsimpGen`.

**The theorem over this view is about the definition in the logic.** For a function in `copied`, with `@[implemented_by]` or `@[extern]` and no
proved equation, the program that Lean itself compiles can give another value: `f n := n + 1` with `@[implemented_by]` a function that returns 0
has the theorem for the value of the definition, and `#eval` gives 0. The premises do not record this, since the view has no
`implementedBy?` for these functions. So whoever uses this module must name them to the user. The command `hydropus` does not use it. -/
def cleanView (v : EnvView) (copied : NameSet) : EnvView :=
  { v with
    find? := fun n => (v.find? n).map fun ci =>
      let ci := withType (RCBDriver.dropTactics ci.type) ci
      match ci with
      | .defnInfo d => .defnInfo { d with value := RCBDriver.dropTactics d.value }
      | .thmInfo d => .thmInfo { d with value := RCBDriver.dropTactics d.value }
      | ci => ci
    implementedBy? := fun n => if copied.contains (CsimpGen.origName n) then none else v.implementedBy? n }

/-- The names of the constants below `roots` that the clean view changes and whose change Lean's kernel does not accept. -/
def unclean (roots : List Name) (v w : EnvView) : MetaM (List Name) := roots.filterM fun n => do
  let some a := v.find? n | return false
  let some b := w.find? n | return false
  let ty ← if a.type == b.type then pure true else kernelDefEq a.levelParams [] a.type b.type (n.str "type")
  let val ← match a, b with
    | .defnInfo x, .defnInfo y => if x.value == y.value then pure true else kernelDefEq a.levelParams [] x.value y.value n
    | _, _ => pure true
  return !(ty && val)

/-- **The source with the clean view**, its names computed over this view, also those that only proofs reach (the typed environment types the
proofs). -/
def cleanSource (s : FrontSrc) (copied : NameSet) (roots : List Name) : FrontSrc :=
  let view := cleanView s.view copied
  let ((), (_, order)) := (roots.forM (Middle.FrontProg.Closed.Inst.visit view)).run ({}, #[])
  { s with names := order.toList.reverse, view }

end LcnfGen.Logic
