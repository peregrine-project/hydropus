import Hydropus.IO.CodePairData

/-! # Instances: the first part of the check of the kernel operations for `twiceTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem tw_ops1 : opsB1 twU = true := by decide +kernel

end Hydropus.IO.Instance
