import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.Ops -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: the other checks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_sigma : (machineSigmaB rsP.view rsP.cfg rsP.P && natBindsB U0.B && boolBindsB U0.B &&
    boolNPB U0.E U0.B) = true := by decide +kernel

theorem rs_fo : foChecksB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

theorem rs_types :
    EraseProof.Machine.Iface2.opTypesB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
