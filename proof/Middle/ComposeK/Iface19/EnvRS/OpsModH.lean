import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.ModSplit

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mod`, judgement 10

Memory: this evaluation needs 22 GB, and thirteen others of this directory need 9 to 16 GB. They are in two lanes, in each
of which a module imports the one before it, so that Lake never runs more than two of them together:
`OpsModH`, `OpsModA`, `Rest`, `OpsModB`, `OpsModD`, `OpsModG` and `OpsModC`, `OpsModE`, `OpsModF`, `ValA` to `ValE`.
A third lane has the modules of 6 to 8 GB: `OpsC`, `OpsB`, `Ops`, `RestB`, `Dec`, `DecLe`, `DecLt`. Nothing of the module
before is used.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface19

theorem rs_mod10 : modEqOn (modJ 300 gen_rsP.props.2 10) U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
