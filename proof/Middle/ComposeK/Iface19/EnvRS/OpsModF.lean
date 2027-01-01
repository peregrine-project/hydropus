import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModE -- only for the order (memory), see `OpsModH`
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 15 to 17

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod15 : modEqOn (modJ 300 gen_rsP.props.2 15) U0.B = true := by decide +kernel
theorem rs_mod16 : modEqOn (modJ 300 gen_rsP.props.2 16) U0.B = true := by decide +kernel
theorem rs_mod17 : modEqOn (modJ 300 gen_rsP.props.2 17) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
