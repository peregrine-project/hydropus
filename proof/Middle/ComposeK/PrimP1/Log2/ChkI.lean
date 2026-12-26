import Middle.ComposeK.PrimP1.Log2.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `log2Main 6`: `Nat.div`, judgements 5 to 8

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Log2

set_option Elab.async false

theorem div5 : divEqOn (divJS (stops% L0.B (divStops 5)) 300 gen_log2A.props.2 5) L0.B = true := by
  decide +kernel
theorem div6 : divEqOn (divJS (stops% L0.B (divStops 6)) 300 gen_log2A.props.2 6) L0.B = true := by
  decide +kernel
theorem div7 : divEqOn (divJS (stops% L0.B (divStops 7)) 300 gen_log2A.props.2 7) L0.B = true := by
  decide +kernel
theorem div8 : divEqOn (divJS (stops% L0.B (divStops 8)) 300 gen_log2A.props.2 8) L0.B = true := by
  decide +kernel

end Middle.Prim.Log2
