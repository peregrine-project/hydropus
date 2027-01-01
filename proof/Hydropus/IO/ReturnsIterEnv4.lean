import Hydropus.IO.ReturnsIterData

/-! # Instances: the first part of the check of the kernel operations for `sqPair`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem sq_ops1 : opsB1 sqU = true := by decide +kernel

end Hydropus.IO.Instance
