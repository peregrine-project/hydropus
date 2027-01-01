import Middle.ComposeK.Iface19.EnvCB.CompLit
import Middle.Feat.TypOnce.Units

/-! # The benchmark `const_fold`: the λ□ passes, the guard of pass B and the names

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

set_option Elab.async false

theorem cb_eta : Middle.EtaOps.etaOps cbL0 = cbL1 := by kernel_rfl
theorem cb_mid : Middle.Unrec.boxProg 3 cbL1 = some cbL2 := by kernel_rfl
theorem cb_guard : LcnfProof.PassB.N.WfB.wfE3B cbL2 = true := by decide +kernel
theorem cb_codes : codes cbNames = cbCodes := by decide +kernel
theorem cb_namesC : namesC cbM cbCodes = true := by decide +kernel

end Middle.ComposeK.Iface19
