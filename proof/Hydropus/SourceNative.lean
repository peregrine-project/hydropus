import Hydropus.NativeCopy

/-!
# The parts of the source stage as machine code, for measurements

`sourceTool` is `Hydropus.SourceTimes.sourceTool` as machine code, in the way of `StatementNative.lean`. From `proof/Middle`: `lb build Hydropus.SourceTimes`, then
`lb build Hydropus.SourceNative:dynlib`. After a change of the copied code the number here has to change. Copy 5.

This is a tool for measurements: no theorem and no command uses it.
-/

namespace Hydropus.SourceNative

/-- As in `StatementNative.lean`. -/
initialize noCopies : Lean.TagDeclarationExtension ← Lean.mkTagDeclarationExtension
initialize noOverrides : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}
def initStage : Lean.Option Bool := { name := `erase_lcnf.init, defValue := false }

native_code sourceTool : Bool → (String → IO Unit) → Bool → Lean.Expr → Lean.MetaM (List Lean.ConstantInfo × List (Lean.Name × Lean.Expr)) :=
  Hydropus.SourceTimes.sourceTool from Hydropus.SourceTimes with
  Erasure.valueOverrides := noOverrides, Erasure.FromLCNF.erase_lcnf.init := initStage,
  Middle.FrontProg.EqDef.etaCopyExt := noCopies

end Hydropus.SourceNative
