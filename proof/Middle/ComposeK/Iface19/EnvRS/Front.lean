import Middle.ComposeK.Iface17.ChainH
import Middle.ComposeK.Iface19.ProgsRBeans

/-! # The benchmark `rbmap_beans`: the front's checks

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface17

theorem rs_front : frontCHB rsP = true := by decide +kernel

end Middle.ComposeK.Iface19
