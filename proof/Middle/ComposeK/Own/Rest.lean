import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Own.Gen

/-! # The environment of `listMain`: the other checks

`ls_pre` is the check of the compiled bodies, among them the ones of the table for `List.map` and
`List.append`: each is the Lean form of a term of its function's type in the generated environment.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem ls_names : viewNamesB listMainS.view listMainS.names = true := by decide +kernel

theorem ls_pre : (preDefsCheck 300 300 L0.E L0.B gen_listS.props.2 listMainS.view listMainS.cfg
    listMainS.P).toBool = true := by decide +kernel

theorem ls_sigma : (machineSigmaB listMainS.view listMainS.cfg listMainS.P && natBindsB L0.B &&
    boolBindsB L0.B && boolNPB L0.E L0.B) = true := by decide +kernel

theorem ls_fo : foChecksB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel

theorem ls_types :
    EraseProof.Machine.Iface2.opTypesB 300 L0.E gen_listS.props.2 L0.B = true := by decide +kernel

end Middle.ComposeK.Own
