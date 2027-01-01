import Asm.Instances
import NaturalModel.AsmModel

/-!
# The evaluation of the assembly model is the reference evaluation

The parameters `ρ` of the assembly model name flags and an evaluation of λ□. The passes are proved for the reference
evaluation `IRSem.LBox.Ref`. `Std ρ` says that `ρ` uses it. For a `ρ` that is written without an evaluation both
fields are `rfl`.
-/

open EraseProof Erasure
open NaturalModel.SetModel.Real (RParams Ev Plain)

namespace AsmF

/-- `ρ` uses the reference evaluation of λ□. -/
structure Std (ρ : RParams) : Prop where
  /-- The flags are those of `Ref`. -/
  fl : ρ.fl = defaultFlags
  /-- The evaluation is `LBEval`. -/
  plain : Plain ρ

/-- The evaluation of `ρ` is `Ref`. -/
theorem Std.ref {ρ : RParams} (h : Std ρ) {t v : LBTerm} (he : Ev ρ t v) : IRSem.LBox.Ref ρ.lenv t v := by
  rw [h.plain.ev, h.fl] at he
  exact he

end AsmF
