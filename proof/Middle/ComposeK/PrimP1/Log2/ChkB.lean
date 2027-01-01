import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.Ops
import Middle.ComposeK.PrimP1.Log2.Gen

/-! # `log2Main 6`: the equations of `ble`, `add`, `beq`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Log2

set_option Elab.async false

theorem log2_ble : bleEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_add : addEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_beq : beqEqB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Log2
