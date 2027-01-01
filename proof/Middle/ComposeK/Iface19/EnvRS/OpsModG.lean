import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModD -- only for the order (memory), see `OpsModH`
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgements 1 and 2

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mod1 : modEqOn (modJ 300 gen_rsP.props.2 1) U0.B = true := by decide +kernel
theorem rs_mod2 : modEqOn (modJ 300 gen_rsP.props.2 2) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
