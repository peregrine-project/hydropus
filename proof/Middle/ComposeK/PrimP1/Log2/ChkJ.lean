import Middle.ComposeK.PrimP1.Log2.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `log2Main 6`: `Nat.div`, judgements 9, 11 and 12

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

set_option Elab.async false

theorem div9 : divEqOn (divJS (stops% L0.B (divStops 9)) 300 gen_log2A.props.2 9) L0.B = true := by
  decide +kernel
theorem div11 : divEqOn (divJS (stops% L0.B (divStops 11)) 300 gen_log2A.props.2 11) L0.B = true := by
  decide +kernel
theorem div12 : divEqOn (divJS (stops% L0.B (divStops 12)) 300 gen_log2A.props.2 12) L0.B = true := by
  decide +kernel

end Middle.Prim.Log2
