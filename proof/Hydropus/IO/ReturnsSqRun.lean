import Hydropus.IO.ReturnsIterData
import Middle.E2E.RealRelGen

/-!
# The source of `sqPair` computes `x * x + 4` for all `x`

`#real_fun` runs the source symbolically, with `Nat.add` and `Nat.mul` as recursions on their second argument, and builds the proof, which the kernel checks.
-/

set_option autoImplicit false

namespace Hydropus.IO.Instance
open KleeneReal

#real_decls Q := sqPair
#real_fun Q := Nat.add Nat.mul sqPair

/-- The declarations of the model for `sqPair`. -/
noncomputable abbrev sqP : List Lean.ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView sq.model) (modelNames sq.model)

/-- **The source of `sqPair` computes `x * x + 4` for all `x`.** -/
theorem sq_at : RunsAt sqP sqU.src.e (fun x => x * x + 4) := by
  rw [show sqP = Q.P by krfl, show sqU.src.e = .const ``sqPair .nil by krfl]
  exact .of_runsTo (.of_ev (by krfl) (fun _ => by krfl) Q.Hydropus.IO.Instance.sqPair)

end Hydropus.IO.Instance
