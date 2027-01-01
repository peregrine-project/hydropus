import Middle.ComposeK.PrimArity.Gen
import Middle.ComposeK.PrimP1.DivModStop

/-! # `arityMain 20`: `Nat.div`, judgement 10

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

theorem div10 : divEqOn (divJS (stops% L0.B (divStops 10)) 300 gen_arityA.props.2 10) L0.B = true := by
  decide +kernel

end Middle.Prim.Arity
