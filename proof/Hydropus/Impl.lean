import Lean

/-!
# The attribute `@[hydropus_impl]`

```
def g … := …                       -- a fast definition
@[implemented_by g] def f … := …   -- the definition for proofs
@[hydropus_impl] theorem f_eq_g : @f = @g := …      -- or: theorem f_eq_g (x) (y) : f x y = g x y := …
```

Lean runs `g` for `f` and asks for no proof. The attribute on the theorem tells Hydropus that `f` is `g`: it compiles `g`, and its theorem covers
the program. It adds the theorem `f._hydropus_eq : @f = @g`, which the compiler finds by this name (`Middle/Inline/Hyd/Repl.lean`). From a
theorem about `f x y` it derives the equation of the functions by `funext`.
-/

open Lean Meta

namespace Hydropus

/-- The equation `@f = @g` and its proof, from a theorem `∀ xs, f xs = g xs`. -/
def functionEq (thm : Name) : MetaM (Name × Name × Expr × Expr) := do
  let ci ← getConstInfo thm
  unless ci matches .thmInfo _ do throwError "`@[hydropus_impl]` is for a theorem"
  let bad {α : Type} : MetaM α :=
    throwError "`@[hydropus_impl]`: the theorem must be `@f = @g` or `∀ x y …, f x y … = g x y …` for two definitions `f` and `g`"
  forallTelescope ci.type fun xs b => do
    let some (_, lhs, rhs) := b.eq? | bad
    let (.const f us, .const g vs) := (lhs.getAppFn, rhs.getAppFn) | bad
    unless lhs.getAppArgs == xs && rhs.getAppArgs == xs do bad
    unless us.all (· matches .param _) && us.eraseDups.length == us.length && ci.levelParams.all (us.contains <| .param ·) do bad
    let mut pf := mkAppN (.const thm (ci.levelParams.map .param)) xs
    for x in xs.reverse do pf ← mkFunExt (← mkLambdaFVars #[x] pf)
    return (f, g, ← mkEq (.const f us) (.const g vs), pf)

initialize registerBuiltinAttribute {
  name := `hydropus_impl
  descr := "the theorem says that a definition is equal to its `@[implemented_by]` target; Hydropus compiles the target"
  applicationTime := .afterCompilation
  add := fun thm stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwError "`@[hydropus_impl]` is a global attribute"
    let (f, g, type, value) ← (functionEq thm).run'
    unless Compiler.getImplementedBy? (← getEnv) f == some g do
      throwError "`@[hydropus_impl]`: `{f}` does not have the attribute `@[implemented_by {g}]`. For another equation use `@[csimp]`"
    if let some a := (← collectAxioms thm).find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then
      throwError "`@[hydropus_impl]`: the theorem depends on the axiom `{a}`"
    addDecl <| .thmDecl { name := .str f "_hydropus_eq", levelParams := (← getConstInfo thm).levelParams, type, value } }

end Hydropus
