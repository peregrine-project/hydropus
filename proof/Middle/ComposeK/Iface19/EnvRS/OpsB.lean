import EraseProof.MachineEnv.SubShl
import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsC -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: `Nat.beq`, `Nat.sub`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_beq : beqEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel
theorem rs_sub : subEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
