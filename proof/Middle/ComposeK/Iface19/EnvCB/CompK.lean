import Middle.ComposeK.Iface19.K1Split
import Middle.ComposeK.Iface19.ProgsCF
import Middle.Feat.TypOnce.NamesCode
import Middle.Feat.TypOnce.Units

/-! # The benchmark `const_fold`: the front pass K1, the closure

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

val_lit cbD0 : List Lean.ConstantInfo := runDeps cbP

theorem cb_deps : runDeps cbP = some cbD0 := by kernel_rfl

end Middle.ComposeK.Iface19
