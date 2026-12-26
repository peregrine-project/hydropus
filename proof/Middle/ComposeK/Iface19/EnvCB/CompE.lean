import Middle.ComposeK.Iface19.EnvCB.CompK
import Middle.ComposeK.Iface19.EnvCB.CompLit

/-! # The benchmark `const_fold`: the front pass K1, the erasure

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

theorem cb_erase : runErase cbP cbD0 = some cbL0 := by kernel_rfl

theorem cb_K1 : Middle.Feat.TypOnce.runK1 cbP = some cbL0 := runK1_of_parts cb_deps cb_erase

end Middle.ComposeK.Iface19
