import Hydropus.IO.CodePairData

/-! # Instances: the other checks of the source of `twiceTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem tw_end : Middle.ComposeK.Iface9.frontEndB twU.src = true := by decide +kernel
theorem tw_front : Middle.ComposeK.Iface15.frontChecksCB twU.src = true := by decide +kernel
theorem tw_decls : declsB twU = true := by decide +kernel
theorem tw_rest : restB twU List.nil = true := by decide +kernel

end Hydropus.IO.Instance
