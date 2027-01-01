import Hydropus.IO.ReturnsIterData

/-! # Instances: the equations of `Nat.sub`, `Nat.mul`, `Nat.shiftLeft`, `Nat.pow` and `Nat.div` for `sqPair`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem sq_more₁ : moreB₁ sqU = true := by decide +kernel

end Hydropus.IO.Instance
