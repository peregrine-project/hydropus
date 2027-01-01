import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Rest -- only for the order (memory), see `OpsModH`
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 3 to 5

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod3 : modEqOn (modJ 300 gen_rsP.props.2 3) U0.B = true := by decide +kernel
theorem rs_mod4 : modEqOn (modJ 300 gen_rsP.props.2 4) U0.B = true := by decide +kernel
theorem rs_mod5 : modEqOn (modJ 300 gen_rsP.props.2 5) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
