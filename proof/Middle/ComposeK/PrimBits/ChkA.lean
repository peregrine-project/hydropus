import Middle.ComposeK.PrimBits.Env

/-! # `bitsMain`: the names and the conditions on the view

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem bits_names : viewNamesB bitsA.view bitsA.names = true := by decide +kernel
theorem bits_sigma : (machineSigmaB bitsA.view bitsA.cfg bitsA.P && natBindsB L0.B && boolBindsB L0.B &&
    boolNPB L0.E L0.B) = true := by decide +kernel

end Middle.Prim.Bits
