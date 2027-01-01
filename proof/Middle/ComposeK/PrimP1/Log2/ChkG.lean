import EraseProof.MachineEnv.SubShl
import Middle.ComposeK.PrimP1.Log2.Gen

/-! # `log2Main 6`: the equations of `sub`, `mul`, `shiftLeft`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Log2

set_option Elab.async false

theorem log2_sub : subEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_mul : mulEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_shl : shlEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Log2
