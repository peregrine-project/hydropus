import Middle.ComposeK.Iface19.EnvCB.CompLit

/-! # The benchmark `const_fold`: pass B and the chain guard

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

set_option Elab.async false

theorem cb_chainA : runB1 (chainA cbNames) cbL2 = true := by decide +kernel
theorem cb_chainB : runB1 chainB cbL2 = true := by decide +kernel
theorem cb_chainC : runB1 chainC cbL2 = true := by decide +kernel

end Middle.ComposeK.Iface19
