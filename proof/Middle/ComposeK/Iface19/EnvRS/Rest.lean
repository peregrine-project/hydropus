import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.OpsModA -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: the names and the pre-definitions

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_names : viewNamesB rsP.view rsP.names = true := by decide +kernel

theorem rs_pre :
    (preDefsCheck 300 300 U0.E U0.B gen_rsP.props.2 rsP.view rsP.cfg rsP.P).toBool = true := by
  decide +kernel

end Middle.ComposeK.Iface19
