import Middle.ComposeK.PrimBits.GenI
import Middle.ComposeK.PrimBits.LitsB

/-! # The environment of `bitsMain`: run 4, in two halves

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K9 k9 from L5 l5 : bitsA, 5, 9
#ckpt_step L4 l4 from K9 k9 : bitsA, 5, 8

end Middle.Prim.Bits
