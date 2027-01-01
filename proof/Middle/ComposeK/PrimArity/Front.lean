import Middle.ComposeK.PrimArity.Prog
import Middle.ComposeK.Iface18.Ckpt

/-! # `arityMain 20`: the front conditions and the run of the compiler

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem arity_front : frontCHB arityA = true := by decide +kernel
theorem arity_run : (runKE 3 arityA).isSome = true := by decide +kernel

end Middle.Prim.Arity
