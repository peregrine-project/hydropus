import Hydropus.IO.ReturnsIterData

/-! # Instances: the other checks of the source of `sqPair`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem sq_end : Middle.ComposeK.Iface9.frontEndB sqU.src = true := by decide +kernel
theorem sq_front : Middle.ComposeK.Iface15.frontChecksCB sqU.src = true := by decide +kernel
theorem sq_decls : declsB sqU = true := by decide +kernel
theorem sq_rest : restB sqU List.nil = true := by decide +kernel

end Hydropus.IO.Instance
