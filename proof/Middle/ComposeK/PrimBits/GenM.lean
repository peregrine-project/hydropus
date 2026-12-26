import Middle.ComposeK.PrimBits.GenLb
import Middle.ComposeK.PrimBits.LitsD4

/-! # The environment of `bitsMain`: run 1, first half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step K3 k3 from L2 l2 : bitsA, 5, 3

end Middle.Prim.Bits
