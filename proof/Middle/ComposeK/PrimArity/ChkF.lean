import EraseProof.MachineEnv.SubShl
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: the equation of `shiftLeft`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Arity

theorem arity_shl : shlEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Arity
