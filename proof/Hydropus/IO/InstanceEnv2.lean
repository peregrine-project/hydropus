import Hydropus.IO.InstanceGen

/-! # Instances: the second part of the check of the kernel operations for `addTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem two_ops2 : opsB2 twoU = true := genB_of_run twoG.run (by decide +kernel)

end Hydropus.IO.Instance
