import Middle.ComposeK.PrimArity.Gen
import Middle.ComposeK.PrimArity.Entry

/-! # `arityMain 20`: the equation of `Nat.shiftRight`, with `Nat.div` opaque

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

theorem arity_shr : shrEqSB (stops% L0.B (List.cons ``Nat.div List.nil)) 300 L0.E gen_arityA.props.2 L0.B = true := by
  decide +kernel

end Middle.Prim.Arity
