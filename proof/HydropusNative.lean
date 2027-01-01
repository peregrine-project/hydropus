import Hydropus.Config
import Hydropus.NativeCopy

/-!
# The compiler as machine code

`native` is `Hydropus.answer` (`Hydropus/Backend.lean`) as machine code, for the shell tool. Its code is copied from the compiled modules
(`Hydropus/NativeCopy.lean`), so the tool is not linked with the proofs and Mathlib, and this module does not import them: their notations
and extensions stay out of the environment of a user's file (`Hydropus/Load.lean`).
-/

namespace Hydropus

/-- Stands for `Erasure.valueOverrides`: no value is replaced. -/
initialize noOverrides : IO.Ref (Std.HashMap Lean.Name Lean.Expr) ← IO.mkRef {}

/-- Stands for the option `erase_lcnf.init`, at its default. It is not registered, so that a user's file may import the module that
registers it. -/
def initStage : Lean.Option Bool := { name := `erase_lcnf.init, defValue := false }

/-- Stands for `RCBDriver.Proofs.fullRef`: the imports of a `module` with their private parts. -/
initialize fullImports : IO.Ref (Option (Array Lean.Name × Lean.Environment)) ← IO.mkRef none

native_code native : Backend := Hydropus.answer from Hydropus.Backend with
  Erasure.valueOverrides := noOverrides, Erasure.FromLCNF.erase_lcnf.init := initStage,
  Middle.FrontProg.EqDef.etaCopyExt := noCopies, RCBDriver.Proofs.fullRef := fullImports

end Hydropus
