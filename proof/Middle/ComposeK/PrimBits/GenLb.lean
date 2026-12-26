import Middle.ComposeK.PrimBits.GenL

/-! # The environment of `bitsMain`: run 2, second half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step L2 l2 from K5 k5 : bitsA, 5, 4

end Middle.Prim.Bits
