import Middle.ComposeK.Iface19.EnvRS.CompLit
import Middle.Feat.TypOnce.Units

/-! # The benchmark `rbmap_beans`: the λ□ passes, the guard of pass B and the names

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

set_option Elab.async false

theorem rs_eta : Middle.EtaOps.etaOps rsL0 = rsL1 := by kernel_rfl
theorem rs_mid : Middle.Unrec.boxProg 3 rsL1 = some rsL2 := by kernel_rfl
theorem rs_guard : LcnfProof.PassB.N.WfB.wfE3B rsL2 = true := by decide +kernel
theorem rs_codes : codes rsNames = rsCodes := by decide +kernel
theorem rs_namesC : namesC rsM rsCodes = true := by decide +kernel

end Middle.ComposeK.Iface19
