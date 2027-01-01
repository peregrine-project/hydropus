import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Own.Gen

/-! # The front's checks and the compiler's run at `listMain_own 2`

Counterpart: none (a test program). -/

open EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem ls_hook : hookOn listMainS L0.ζ L0.E gen_listS.props.2 L0.B = true := by decide +kernel
theorem ls_front : frontCHB listMainS = true := by decide +kernel
theorem ls_run : (runKE 3 listMainS).isSome = true := by decide +kernel

end Middle.ComposeK.Own
