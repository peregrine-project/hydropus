import NaturalModel.LBEvalFuel.MachineSound
import NaturalModel.LBEvalFuel.Run

/-!
# `ToExpr` instances for λ□ programs

Derived `ToExpr` instances for the λ□ syntax (`LBTerm`) and its global declarations, so that an
emitted program can be written down as a Lean term.
-/

open Lean Elab Command EraseProof

namespace NaturalModel.LBEvalFuel

deriving instance ToExpr for ModPath
deriving instance ToExpr for Kername
deriving instance ToExpr for BinderName
deriving instance ToExpr for InductiveId
deriving instance ToExpr for ProjectionInfo
deriving instance ToExpr for PrimTag

instance : ToExpr PrimVal where
  toExpr p := match p with
    | ⟨.primInt, v⟩ =>
      mkApp4 (.const ``Sigma.mk [0, 0]) (.const ``PrimTag []) (.const ``PrimModel [])
        (.const ``PrimTag.primInt []) (toExpr v)
  toTypeExpr := .const ``PrimVal []

deriving instance ToExpr for FixDef
deriving instance ToExpr for LBTerm
deriving instance ToExpr for ConstructorBody
deriving instance ToExpr for ProjectionBody
deriving instance ToExpr for AllowedEliminations
deriving instance ToExpr for OneInductiveBody
deriving instance ToExpr for RecursivityKind
deriving instance ToExpr for MutualInductiveBody
deriving instance ToExpr for ConstantBody
deriving instance ToExpr for GlobalDecl

/-- `lb_program p := f`: `p` is the program `#erase f` emits (environment, main term). -/
elab "lb_program " p:ident " := " f:ident : command => do
  let fname ← liftCoreM <| realizeGlobalConstNoOverload f
  let (lenv, main) ← liftCoreM <| eraseProgram fname
  let val := toExpr (lenv, main)
  let ty := toTypeExpr (GlobalDeclarations × LBTerm)
  liftCoreM <| addAndCompile <| .defnDecl {
    name := p.getId, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }

/-- The erasure of `Bool.true`. -/
def lbTrue : LBTerm := .construct ⟨toKername ``Bool, 0⟩ 1 []

end NaturalModel.LBEvalFuel

open NaturalModel.LBEvalFuel

def evenCheck (_ : Unit) : Bool := Nat.beq (10 % 2) 0

lb_program evenCheckProg := evenCheck

theorem evenCheck_LBEval :
    LBEval defaultFlags evenCheckProg.1 (.app evenCheckProg.2 .box) lbTrue :=
  lbEvalEnv_sound (n := 1000) rfl

/-- A larger check: the sum of `0, …, 29` is `435`, as a `Bool`. -/
def sumCheck (_ : Unit) : Bool := Nat.beq ((List.range 30).foldl Nat.add 0) 435

lb_program sumCheckProg := sumCheck

set_option maxRecDepth 100000 in
theorem sumCheck_LBEval :
    LBEval defaultFlags sumCheckProg.1 (.app sumCheckProg.2 .box) lbTrue :=
  lbEvalEnv_sound (n := 100000) rfl

#print axioms evenCheck_LBEval
#print axioms sumCheck_LBEval
