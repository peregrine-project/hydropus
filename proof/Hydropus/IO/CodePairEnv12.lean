import Hydropus.IO.CodePairIter

/-! # Instances: the other checks of the source of `iterTwo`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem it_end : Middle.ComposeK.Iface9.frontEndB itU.src = true := by decide +kernel
theorem it_front : Middle.ComposeK.Iface15.frontChecksCB itU.src = true := by decide +kernel
theorem it_decls : declsB itU = true := by decide +kernel
theorem it_rest : restB itU List.nil = true := by decide +kernel

end Hydropus.IO.Instance
