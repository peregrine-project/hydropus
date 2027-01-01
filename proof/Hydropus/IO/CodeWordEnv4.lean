import Hydropus.IO.CodeWordData

/-! # Instances: the second part of the check of the kernel operations for `double`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem dbl_ops2 : opsB2 dblU = true := by decide +kernel

end Hydropus.IO.Instance
