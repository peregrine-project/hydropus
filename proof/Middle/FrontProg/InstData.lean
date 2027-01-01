import Batteries.Tactic.OpenPrivate
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import LeanToLambdaBox.Erasure.Entry
import Middle.FrontProg.EqDef
import Middle.InstSpec.Prune
import Middle.InstSpec.Chain
import Middle.LBoxNat.CompositeF
import Middle.FrontProg.Front
import LcnfProof.Keq.Perf.Arith

/-!
# The environment of a program as Lean terms

`#fp_view x := c N` reads the elaboration environment and defines the data of a view for the
program `c N`, as literals (`ToExpr`). It defines three constants, whose names are `x` followed by
a suffix:

* the declarations of the closures of both fragment tests (`collectDepsMachine`, and `collectDeps`
  at `nat := .peano`), with the bodies of the recursive definitions, which the eraser reads through
  `preDef?` at the keys `f._unsafe_rec` and which are the right-hand sides of the theorems `f.eq_def` (`EqDef.lean`),
  and the `@[macro_inline]` definitions inlined in them;
* the names among them that are `@[extern]`;
* their inline attributes.

`viewOf` is the view over these data (`find? := findConst`).
-/

open Lean Elab Command Erasure EraseProof

namespace Middle.FrontProg.Inst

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

/-- The configuration of the eraser with machine `Nat`s and `structural := .unsafeRec`. `Int` is ordinary data: a case on it is a case
on its constructors (`intCtors`), so the logical definitions of the operations of `Int` are compiled like any other definition. -/
def cfgK : ErasureConfig := { nat := .machine, structural := .unsafeRec, intCtors := true }

/-- The view over the data of `#fp_view`. -/
def viewOf (D : List ConstantInfo) (ext : List Name) (inl : List (Name × Compiler.InlineAttributeKind)) :
    EnvView where
  find? := findConst D
  isExtern n := ext.contains n
  inlineAttr? n := (inl.find? (·.1 == n)).map (·.2)
  implementedBy? _ := none

/-- `#fp_view x := c N`: the declarations, `@[extern]` names and inline attributes of the
closures of `c N`, as three definitions whose names are `x` followed by a suffix. -/
elab "#fp_view " x:ident " := " c:ident n:num : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let e : Lean.Expr := .app (.const cn List.nil) (.lit (.natVal n.getNat))
  let cfgP : ErasureConfig := { cfgK with nat := .peano }
  -- the bodies of the recursive definitions of the closures, by the rule of `EqDef.lean`
  let bodies ← liftTermElabM <| EqDef.closeBodies fun view =>
    let dM := match collectDepsMachine view cfgK e with | .ok d => d | .error _ => []
    let dP := match collectDeps view cfgP e with | .ok d => d | .error _ => []
    (dM ++ dP).map (·.name)
  let env ← getEnv
  let view := EqDef.viewWith env bodies.bodies
  let dM ← match collectDepsMachine view cfgK e with
    | .ok d => pure d
    | .error err => throwError "collectDepsMachine: {err.describe}"
  let dP ← match collectDeps view cfgP e with
    | .ok d => pure d
    | .error err => throwError "collectDeps: {err.describe}"
  let names0 := ((dM ++ dP).map (·.name)).eraseDups
  let extra := names0.filterMap fun m =>
    let u := m ++ `_unsafe_rec
    if (view.find? u).isSome then some u else none
  -- the `@[macro_inline]` definitions that `preDef?` inlines in the bodies
  let comps := extra.filterMap fun u => match view.find? u with
    | some (.defnInfo d) => some d.value
    | _ => none
  let macros := (macroInlineClosure (EnvView.ofEnvironment env) 10000 comps List.nil).filter
    fun m => !names0.contains m
  let names := names0 ++ extra ++ macros
  let D := names.filterMap view.find?
  let ext := names.filter (Lean.isExtern env)
  let inl := names.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)
  let ns ← getCurrNamespace
  let mk (suffix : String) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name := ns ++ x.getId.appendAfter suffix, levelParams := List.nil, type := ty, value := val,
        hints := .abbrev, safety := .safe }
  mk "_decls" (toTypeExpr (List ConstantInfo)) (toExpr D)
  mk "_ext" (toTypeExpr (List Name)) (toExpr ext)
  mk "_inl" (toTypeExpr (List (Name × Compiler.InlineAttributeKind))) (toExpr inl)

/-- `unit` of `benchmarks/FromLeanCommon.lean`. -/
def unitB (_ : Unit) : Unit := .unit

/-- The entry `m3_unit`, over
`unitB`. -/
def m3_unit (_ : Nat) : Nat := match unitB () with | () => 0

#fp_view arith1 := Perf.Arith.benchArith 1
#fp_view unit0 := Middle.FrontProg.Inst.m3_unit 0

/-- The view of `benchArith 1`. -/
def viewArith1 : EnvView := viewOf arith1_decls arith1_ext arith1_inl

/-- The view of `m3_unit 0`. -/
def viewUnit0 : EnvView := viewOf unit0_decls unit0_ext unit0_inl

end Middle.FrontProg.Inst
