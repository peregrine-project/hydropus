import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Own.Gen

/-! # The source value of `listMain_own 2`

`ls_value` is the run of the source: at each call of `List.map` and `List.append` it goes on with the body of
the table, after the check that the call converts to that body in the generated environment.

Counterpart: none (a test program). -/

open EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface18

set_option Elab.async false

theorem ls_main : mainB 300 300 L0.E L0.B gen_listS.props.2 listMainS.e = true := by decide +kernel
theorem ls_value : evalOn listMainS 400 8 L0.ζ L0.E gen_listS.props.2 L0.B = true := by decide +kernel

end Middle.ComposeK.Own
