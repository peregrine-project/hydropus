import Middle.ComposeK.PrimP1.Log2.Prog
import Middle.ComposeK.Iface18.Ckpt

/-! # `log2Main 6`: the front conditions and the run of the compiler

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem log2_front : frontCHB log2A = true := by decide +kernel
theorem log2_run : (runKE 3 log2A).isSome = true := by decide +kernel

end Middle.Prim.Log2
