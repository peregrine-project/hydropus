import Middle.ComposeK.PrimBits.GenMb
import Middle.ComposeK.PrimBits.LitsC

/-! # The environment of `bitsMain`: run 0, first half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step K1 k1 from L1 l1 : bitsA, 5, 1

end Middle.Prim.Bits
