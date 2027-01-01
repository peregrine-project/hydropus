import Hydropus.NativeCopy

/-!
# The stages of `validate` as machine code, for measurements

`stageTimes` is `Hydropus.stageTimes` of `Hydropus/StageTimes.lean` as machine code, in the way of `HydropusNative.lean`. From `proof/Middle`: `lb build Hydropus.StageTimes`, then
`lb build Hydropus.StatementNative:dynlib`; a script loads the library with `lean --load-dynlib=…`. Lake does not see that this module reads `StageTimes`: after a change of the compiler or the
checker the number here has to change. Copy 5.

This is a tool for measurements: no theorem and no command uses it.
-/

namespace Hydropus.StatementNative

/-- As `Hydropus.noCopies`. Not that one: with an import of `Hydropus.Config` Lake compiles the C files of the whole library `Hydropus` for the shared library. -/
initialize noCopies : Lean.TagDeclarationExtension ← Lean.mkTagDeclarationExtension

/-- As in `HydropusNative.lean`. -/
initialize noOverrides : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}
def initStage : Lean.Option Bool := { name := `erase_lcnf.init, defValue := false }

native_code stageTimes : Nat → (String → IO Unit) → Lean.Expr → Lean.MetaM Unit := Hydropus.stageTimes from Hydropus.StageTimes with
  Erasure.valueOverrides := noOverrides, Erasure.FromLCNF.erase_lcnf.init := initStage,
  Middle.FrontProg.EqDef.etaCopyExt := noCopies

end Hydropus.StatementNative
