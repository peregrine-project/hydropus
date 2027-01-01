import Middle.ComposeK.PrimArity.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `arityMain 20`: `Nat.div`, judgements 0 to 4

The checks are split over `DivA`, `DivB`, `DivC` as for `Nat.log2` (`PrimP1/Log2/`). Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

theorem div0 : divEqOn (divJS (stops% L0.B (divStops 0)) 300 gen_arityA.props.2 0) L0.B = true := by
  decide +kernel
theorem div1 : divEqOn (divJS (stops% L0.B (divStops 1)) 300 gen_arityA.props.2 1) L0.B = true := by
  decide +kernel
theorem div2 : divEqOn (divJS (stops% L0.B (divStops 2)) 300 gen_arityA.props.2 2) L0.B = true := by
  decide +kernel
theorem div3 : divEqOn (divJS (stops% L0.B (divStops 3)) 300 gen_arityA.props.2 3) L0.B = true := by
  decide +kernel
theorem div4 : divEqOn (divJS (stops% L0.B (divStops 4)) 300 gen_arityA.props.2 4) L0.B = true := by
  decide +kernel

end Middle.Prim.Arity
