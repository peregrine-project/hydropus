import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgement 10

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

theorem rs_mod10 : modEqOn (modJ 300 gen_rsP.props.2 10) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
