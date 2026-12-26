import Middle.ComposeK.Iface19.EnvRS.CompLit

/-! # The benchmark `rbmap_beans`: pass B and the first part of the chain guard

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

theorem rs_chainA : runB1 (chainA rsNames) rsL2 = true := by decide +kernel

end Middle.ComposeK.Iface19
