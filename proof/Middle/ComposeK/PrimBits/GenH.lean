import Middle.ComposeK.PrimBits.GenG
import Middle.ComposeK.PrimBits.LitsB1

/-! # The environment of `bitsMain`: run 6, in two halves

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K13 k13 from L7 l7 : bitsA, 5, 13
#ckpt_step L6 l6 from K13 k13 : bitsA, 5, 12

end Middle.Prim.Bits
