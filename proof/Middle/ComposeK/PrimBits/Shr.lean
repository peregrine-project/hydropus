import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.PrimBits.Env

/-! # `Nat.shiftRight 6 1`: the main term, the value and the hook

The environment is the one of `bitsMain`, which declares `Nat.shiftRight`; so only the checks of the main term are new.

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- The source with the main term `Nat.shiftRight 6 1`. -/
def shrA : FrontSrc :=
  bitsS (.app (.app (.const ``Nat.shiftRight List.nil) (.lit (.natVal 6))) (.lit (.natVal 1)))

theorem shr_main : mainB 300 300 L0.E L0.B hE0 shrA.e = true := by decide +kernel
theorem shr_value : evalOn shrA 400 3 L0.ζ L0.E hE0 L0.B = true := by decide +kernel
theorem shr_hook : hookOn shrA L0.ζ L0.E hE0 L0.B = true := by decide +kernel

end Middle.Prim.Bits
