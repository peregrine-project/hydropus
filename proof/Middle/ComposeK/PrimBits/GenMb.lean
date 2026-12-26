import Middle.ComposeK.PrimBits.GenM

/-! # The environment of `bitsMain`: run 1, second half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step L1 l1 from K3 k3 : bitsA, 5, 2

end Middle.Prim.Bits
