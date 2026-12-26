import Middle.ComposeK.PrimBits.Src
import Middle.ComposeK.Iface18.Ckpt

/-! # `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`: the compiler returns a program

The three need `Nat.land`, `Nat.lor`, `Nat.xor` in the guard's list (`E2E.NatW.goodW`) and in pure-veir's `specPrims`.

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem land_run : (runKE 3 landA).isSome = true := by decide +kernel
theorem lor_run : (runKE 3 lorA).isSome = true := by decide +kernel
theorem xor_run : (runKE 3 xorA).isSome = true := by decide +kernel

end Middle.Prim.Bits
