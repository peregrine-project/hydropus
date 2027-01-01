import EraseProof.MachineEnv.Binds
import EraseProof.MachineEnv.Sigma
import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.PrimP1.Log2.Gen

/-! # `log2Main 6`: the names, the main term, the hook and the value

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem log2_names : viewNamesB log2A.view log2A.names = true := by decide +kernel
theorem log2_pre :
    (preDefsCheck 300 300 L0.E L0.B gen_log2A.props.2 log2A.view log2A.cfg log2A.P).toBool = true := by
  decide +kernel
theorem log2_sigma : (machineSigmaB log2A.view log2A.cfg log2A.P && natBindsB L0.B && boolBindsB L0.B &&
    boolNPB L0.E L0.B) = true := by decide +kernel
theorem log2_main : mainB 300 300 L0.E L0.B gen_log2A.props.2 log2A.e = true := by decide +kernel
theorem log2_hook : hookOn log2A L0.ζ L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_value : evalOn log2A 400 2 L0.ζ L0.E gen_log2A.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Log2
