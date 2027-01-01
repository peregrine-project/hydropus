import Middle.ComposeK.Iface19.K1Split
import Middle.ComposeK.Iface19.ProgsRBeans
import Middle.Feat.TypOnce.NamesCode
import Middle.Feat.TypOnce.Units

/-! # The benchmark `rbmap_beans`: the front pass K1, the closure

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

val_lit rsD0 : List Lean.ConstantInfo := runDeps rsP

theorem rs_deps : runDeps rsP = some rsD0 := by kernel_rfl

end Middle.ComposeK.Iface19
