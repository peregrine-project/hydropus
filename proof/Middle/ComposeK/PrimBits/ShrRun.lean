import Middle.ComposeK.PrimBits.Shr
import Middle.ComposeK.Iface18.Ckpt

/-! # `Nat.shiftRight 6 1`: the front conditions, and the compiler returns a program

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem shr_front : frontCHB shrA = true := by decide +kernel
theorem shr_run : (runKE 3 shrA).isSome = true := by decide +kernel

end Middle.Prim.Bits
