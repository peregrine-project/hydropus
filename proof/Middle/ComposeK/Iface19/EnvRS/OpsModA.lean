import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModH -- only for the order (memory), see there
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgement 0

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

theorem rs_mod0 : modEqOn (modJ 300 gen_rsP.props.2 0) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
