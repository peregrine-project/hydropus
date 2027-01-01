import Middle.ComposeK.PrimArity.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `arityMain 20`: `Nat.div`, judgements 5 to 9, 11 and 12

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

theorem div5 : divEqOn (divJS (stops% L0.B (divStops 5)) 300 gen_arityA.props.2 5) L0.B = true := by
  decide +kernel
theorem div6 : divEqOn (divJS (stops% L0.B (divStops 6)) 300 gen_arityA.props.2 6) L0.B = true := by
  decide +kernel
theorem div7 : divEqOn (divJS (stops% L0.B (divStops 7)) 300 gen_arityA.props.2 7) L0.B = true := by
  decide +kernel
theorem div8 : divEqOn (divJS (stops% L0.B (divStops 8)) 300 gen_arityA.props.2 8) L0.B = true := by
  decide +kernel
theorem div9 : divEqOn (divJS (stops% L0.B (divStops 9)) 300 gen_arityA.props.2 9) L0.B = true := by
  decide +kernel
theorem div11 : divEqOn (divJS (stops% L0.B (divStops 11)) 300 gen_arityA.props.2 11) L0.B = true := by
  decide +kernel
theorem div12 : divEqOn (divJS (stops% L0.B (divStops 12)) 300 gen_arityA.props.2 12) L0.B = true := by
  decide +kernel

end Middle.Prim.Arity
