import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.PrimBits.Env

/-! # `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`: the condition `hookOn` of the compiler theorem

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem land_hook : hookOn landA L0.ζ L0.E hE0 L0.B = true := by decide +kernel
theorem lor_hook : hookOn lorA L0.ζ L0.E hE0 L0.B = true := by decide +kernel
theorem xor_hook : hookOn xorA L0.ζ L0.E hE0 L0.B = true := by decide +kernel

end Middle.Prim.Bits
