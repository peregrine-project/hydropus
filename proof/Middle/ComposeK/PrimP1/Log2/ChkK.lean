import Middle.ComposeK.PrimP1.Log2.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `log2Main 6`: `Nat.div`, judgements 2 and 3

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

set_option Elab.async false

theorem div2 : divEqOn (divJS (stops% L0.B (divStops 2)) 300 gen_log2A.props.2 2) L0.B = true := by
  decide +kernel
theorem div3 : divEqOn (divJS (stops% L0.B (divStops 3)) 300 gen_log2A.props.2 3) L0.B = true := by
  decide +kernel

end Middle.Prim.Log2
