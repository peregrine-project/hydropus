import Hydropus.IO.CodePairData

/-! # Instances: the second part of the check of the kernel operations for `twiceTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem tw_ops2 : opsB2 twU = true := by decide +kernel

end Hydropus.IO.Instance
