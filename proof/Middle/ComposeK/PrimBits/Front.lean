import Middle.ComposeK.PrimBits.Src
import Middle.ComposeK.Iface18.Ckpt

/-! # `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`: the front conditions

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem land_front : frontCHB landA = true := by decide +kernel
theorem lor_front : frontCHB lorA = true := by decide +kernel
theorem xor_front : frontCHB xorA = true := by decide +kernel

end Middle.Prim.Bits
