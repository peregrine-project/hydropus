import Hydropus.IO.InstanceKitGen

/-! # Instances: the environment of `echoKit` and the types of the observations, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem echo_rest : restB echoU echoL = true := genB_of_run echoG.run (by decide +kernel)

end Hydropus.IO.Instance
