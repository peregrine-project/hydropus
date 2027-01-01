import EraseProof.MachineEnv.SubShl
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: the equations of `sub` and `mul`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Arity

set_option Elab.async false

theorem arity_sub : subEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel
theorem arity_mul : mulEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Arity
