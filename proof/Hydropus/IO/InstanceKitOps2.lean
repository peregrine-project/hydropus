import Hydropus.IO.InstanceKitGen

/-! # Instances: the second part of the check of the kernel operations for `echoKit`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem echo_ops2 : opsB2 echoU = true := genB_of_run echoG.run (by decide +kernel)

end Hydropus.IO.Instance
