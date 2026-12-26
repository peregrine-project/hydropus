import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 6 to 8

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod6 : modEqOn (modJ 300 gen_rsP.props.2 6) U0.B = true := by decide +kernel
theorem rs_mod7 : modEqOn (modJ 300 gen_rsP.props.2 7) U0.B = true := by decide +kernel
theorem rs_mod8 : modEqOn (modJ 300 gen_rsP.props.2 8) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
