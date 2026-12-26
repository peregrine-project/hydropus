import Middle.ComposeK.Iface19.EnvRS.CompK
import Middle.ComposeK.Iface19.EnvRS.CompLit

/-! # The benchmark `rbmap_beans`: the front pass K1, the erasure

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

theorem rs_erase : runErase rsP rsD0 = some rsL0 := by kernel_rfl

theorem rs_K1 : Middle.Feat.TypOnce.runK1 rsP = some rsL0 := runK1_of_parts rs_deps rs_erase

end Middle.ComposeK.Iface19
