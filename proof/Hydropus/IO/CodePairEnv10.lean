import Hydropus.IO.CodePairIter

/-! # Instances: the first part of the check of the kernel operations for `iterTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem it_ops1 : opsB1 itU = true := by decide +kernel

end Hydropus.IO.Instance
