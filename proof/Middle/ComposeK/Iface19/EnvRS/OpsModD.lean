import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModB -- only for the order (memory), see `OpsModH`
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 9 and 11

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod9 : modEqOn (modJ 300 gen_rsP.props.2 9) U0.B = true := by decide +kernel
theorem rs_mod11 : modEqOn (modJ 300 gen_rsP.props.2 11) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
