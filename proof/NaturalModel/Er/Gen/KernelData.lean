import NaturalModel.Er.Gen.WalkBuildSrc
import NaturalModel.LBEvalFuel.Reflect

/-!
# A program and its emitted code as Lean terms

`#accept_data x := c` computes the declarations that the program `c` needs, in the order of `ClassicalEnv.E` first
(`GenWalkBuildTest.progOf`), and runs `acceptAll` on them, for `structural := .kernel`. It defines, as literals,

* `x_decls`: the declarations of Lean's environment, the newest first;
* `x_ext`, `x_inl`: which of them are `@[extern]`, and their inline attributes;
* `x_out`: the emitted declarations, the emitted term and the emitted type `Nat`.

`viewOf` is the view over these data. The kernel checks `x_out` against the other data in `KernelRun.lean`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.KernelRun

open Lean Elab Command Erasure EraseProof NaturalModel.E4.Gen NaturalModel.LBEvalFuel

deriving instance ToExpr for DefinitionSafety
deriving instance ToExpr for ReducibilityHints
deriving instance ToExpr for ConstantVal
deriving instance ToExpr for AxiomVal
deriving instance ToExpr for DefinitionVal
deriving instance ToExpr for TheoremVal
deriving instance ToExpr for OpaqueVal
deriving instance ToExpr for QuotKind
deriving instance ToExpr for QuotVal
deriving instance ToExpr for InductiveVal
deriving instance ToExpr for ConstructorVal
deriving instance ToExpr for RecursorRule
deriving instance ToExpr for RecursorVal
deriving instance ToExpr for ConstantInfo
deriving instance ToExpr for Compiler.InlineAttributeKind

/-- The view over a list of declarations. -/
def viewOf (D : List ConstantInfo) (ext : List Name) (inl : List (Name × Compiler.InlineAttributeKind)) : EnvView where
  find? := findConst D
  isExtern n := ext.contains n
  inlineAttr? n := (inl.find? (·.1 == n)).map (·.2)
  implementedBy? _ := none

/-- The setting: Peano numbers, and the recursors of the kernel. -/
def cfgK : ErasureConfig := { nat := .peano, extern := .preferLogical, structural := .kernel }

/-- The default setting of `structural`: recursive definitions are erased through their compiled pre-definitions. -/
def cfgU : ErasureConfig := { nat := .peano, extern := .preferLogical }

/-- The data for the program `c` with the setting `cfg`. The compiled pre-definitions are in `x_pre`: they are declarations of the
view, not of the program. -/
def acceptData (x c : Lean.Ident) (cfg : ErasureConfig) : CommandElabM Unit := do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let (_, D₀) ← liftTermElabM <| GenWalkBuildTest.progOf cn cfg
  let env ← getEnv
  let pre := if cfg.structural matches .kernel then .nil else
    D₀.filterMap fun ci => if ci matches .defnInfo _ then env.find? (Compiler.mkUnsafeRecName ci.name) else none
  let D := D₀ ++ pre
  let names := D.map (·.name)
  if let some n := names.find? fun n => (Compiler.getImplementedBy? env n).isSome then throwError "{n} has implemented_by"
  let ext := names.filter (Lean.isExtern env)
  let inl := names.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)
  let out ← match acceptAll 300 (D₀.map modelDecl) (viewOf D ext inl) cfg (.const cn .nil) with
    | .ok o => pure o
    | .error m => throwError "{cn}: {m}"
  let ns ← getCurrNamespace
  let mk (suffix : String) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name := ns ++ x.getId.appendAfter suffix, levelParams := List.nil, type := ty, value := val,
        hints := .abbrev, safety := .safe }
  mk "_decls" (toTypeExpr (List ConstantInfo)) (toExpr D₀)
  unless pre.isEmpty do mk "_pre" (toTypeExpr (List ConstantInfo)) (toExpr pre)
  mk "_ext" (toTypeExpr (List Name)) (toExpr ext)
  mk "_inl" (toTypeExpr (List (Name × Compiler.InlineAttributeKind))) (toExpr inl)
  mk "_out" (toTypeExpr (GlobalDeclarations × LBTerm × InductiveId)) (toExpr out)

elab "#accept_data " x:ident " := " c:ident : command => acceptData x c cfgK
elab "#accept_dataU " x:ident " := " c:ident : command => acceptData x c cfgU

/-- `m + n` by recursion on `n`. -/
def addN (m : Nat) : Nat → Nat | 0 => m | n + 1 => (addN m n).succ

/-- The program. -/
def prog : Nat := addN 2 3

#accept_data prog := prog

end NaturalModel.E4.Gen.KernelRun
