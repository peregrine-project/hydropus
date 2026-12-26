import Middle.ComposeK.Iface17.ChainH
import Middle.ComposeK.Iface19.ProgsCF

/-! # The benchmark `const_fold`: the front's checks

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface17

theorem cb_front : frontCHB cbP = true := by decide +kernel

end Middle.ComposeK.Iface19
