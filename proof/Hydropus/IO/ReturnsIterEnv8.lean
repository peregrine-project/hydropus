import Hydropus.IO.ReturnsIterData

/-! # Instances: the equations of `Nat.shiftRight`, `Nat.mod`, `Nat.gcd` and the bitwise operations for `sqPair`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem sq_more₂ : moreB₂ sqU = true := by decide +kernel

end Hydropus.IO.Instance
