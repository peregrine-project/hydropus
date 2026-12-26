import Middle.ComposeK.PrimBits.GenKc
import Middle.ComposeK.PrimBits.LitsC1

/-! # The environment of `bitsMain`: run 2, first half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step K5 k5 from L3 l3 : bitsA, 5, 5

end Middle.Prim.Bits
