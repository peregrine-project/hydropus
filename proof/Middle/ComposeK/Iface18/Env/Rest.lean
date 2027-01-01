import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.Env.Gen6

/-! # The environment of the program that compares: the other checks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem cmp_names : viewNamesB cmpP.view cmpP.names = true := by decide +kernel

theorem cmp_pre :
    (preDefsCheck 300 300 G0.E G0.B gen_cmpP.props.2 cmpP.view cmpP.cfg cmpP.P).toBool = true := by
  decide +kernel

theorem cmp_sigma : (machineSigmaB cmpP.view cmpP.cfg cmpP.P && natBindsB G0.B && boolBindsB G0.B &&
    boolNPB G0.E G0.B) = true := by decide +kernel

theorem cmp_fo : foChecksB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel

theorem cmp_types :
    EraseProof.Machine.Iface2.opTypesB 300 G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
