import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvRB.Gen5

/-! # The environment of `rbLtMain`: the other checks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem rb_names : viewNamesB rbP.view rbP.names = true := by decide +kernel

theorem rb_pre :
    (preDefsCheck 300 300 R0.E R0.B gen_rbP.props.2 rbP.view rbP.cfg rbP.P).toBool = true := by
  decide +kernel

theorem rb_sigma : (machineSigmaB rbP.view rbP.cfg rbP.P && natBindsB R0.B && boolBindsB R0.B &&
    boolNPB R0.E R0.B) = true := by decide +kernel

theorem rb_fo : foChecksB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel

theorem rb_types :
    EraseProof.Machine.Iface2.opTypesB 300 R0.E gen_rbP.props.2 R0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
