import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModC -- only for the order (memory), see `OpsModH`
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 12 to 14

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod12 : modEqOn (modJ 300 gen_rsP.props.2 12) U0.B = true := by decide +kernel
theorem rs_mod13 : modEqOn (modJ 300 gen_rsP.props.2 13) U0.B = true := by decide +kernel
theorem rs_mod14 : modEqOn (modJ 300 gen_rsP.props.2 14) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
