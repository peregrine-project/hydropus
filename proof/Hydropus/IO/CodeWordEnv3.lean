import Hydropus.IO.CodeWordData

/-! # Instances: the first part of the check of the kernel operations for `double`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem dbl_ops1 : opsB1 dblU = true := by decide +kernel

end Hydropus.IO.Instance
