import Hydropus.IO.CodePairIter

/-! # Instances: the second part of the check of the kernel operations for `iterTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem it_ops2 : opsB2 itU = true := by decide +kernel

end Hydropus.IO.Instance
