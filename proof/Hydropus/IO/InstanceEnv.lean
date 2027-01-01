import Hydropus.IO.InstanceGen

/-! # Instances: the first part of the check of the kernel operations for `addTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem two_ops1 : opsB1 twoU = true := genB_of_run twoG.run (by decide +kernel)

end Hydropus.IO.Instance
