import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.PrimBits.Env

/-! # `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`: the values

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem land_value : evalOn landA 400 2 L0.ζ L0.E hE0 L0.B = true := by decide +kernel
theorem lor_value : evalOn lorA 400 7 L0.ζ L0.E hE0 L0.B = true := by decide +kernel
theorem xor_value : evalOn xorA 400 5 L0.ζ L0.E hE0 L0.B = true := by decide +kernel

end Middle.Prim.Bits
