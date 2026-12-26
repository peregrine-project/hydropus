import Middle.ComposeK.PrimBits.GenC

/-! # The environment of `bitsMain`: run 10

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_step L10 l10 from L11 l11 : bitsA, 10, 10

end Middle.Prim.Bits
