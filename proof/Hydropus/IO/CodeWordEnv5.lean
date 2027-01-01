import Hydropus.IO.CodeWordData

/-! # Instances: the other checks of the source of `double`, evaluated by the kernel -/

namespace Hydropus.IO.Instance

theorem dbl_end : Middle.ComposeK.Iface9.frontEndB dblU.src = true := by decide +kernel
theorem dbl_front : Middle.ComposeK.Iface15.frontChecksCB dblU.src = true := by decide +kernel
theorem dbl_decls : declsB dblU = true := by decide +kernel
theorem dbl_rest : restB dblU List.nil = true := by decide +kernel

end Hydropus.IO.Instance
