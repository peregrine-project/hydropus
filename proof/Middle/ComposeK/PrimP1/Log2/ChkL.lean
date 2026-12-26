import Middle.ComposeK.PrimP1.Log2.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `log2Main 6`: `Nat.div`, judgement 10

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

set_option Elab.async false

theorem div10 : divEqOn (divJS (stops% L0.B (divStops 10)) 300 gen_log2A.props.2 10) L0.B = true := by
  decide +kernel

end Middle.Prim.Log2
