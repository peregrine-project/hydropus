import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.PrimP1.Log2.Gen

/-! # `log2Main 6`: the first-order types and the types of the operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Log2

set_option Elab.async false

theorem log2_fo : foChecksB 300 L0.E gen_log2A.props.2 L0.B = true := by decide +kernel
theorem log2_types : EraseProof.Machine.Iface2.opTypesB 300 L0.E gen_log2A.props.2 L0.B = true := by
  decide +kernel

end Middle.Prim.Log2
