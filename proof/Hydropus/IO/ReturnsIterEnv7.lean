import Hydropus.IO.ReturnsIterData

/-! # Instances: the check of the kernel operations with a decision for `sqPair`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem sq_dec : decB sqU = true := by decide +kernel

end Hydropus.IO.Instance
