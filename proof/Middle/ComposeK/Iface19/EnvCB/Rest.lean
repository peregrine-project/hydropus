import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The environment of the benchmark `const_fold`: the other checks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem cb_names : viewNamesB cbP.view cbP.names = true := by decide +kernel

theorem cb_pre :
    (preDefsCheck 300 300 J0.E J0.B gen_cbP.props.2 cbP.view cbP.cfg cbP.P).toBool = true := by
  decide +kernel

theorem cb_sigma : (machineSigmaB cbP.view cbP.cfg cbP.P && natBindsB J0.B && boolBindsB J0.B &&
    boolNPB J0.E J0.B) = true := by decide +kernel

theorem cb_fo : foChecksB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel

theorem cb_types :
    EraseProof.Machine.Iface2.opTypesB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel

end Middle.ComposeK.Iface19
