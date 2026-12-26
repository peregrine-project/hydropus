import Middle.ComposeK.PrimBits.GenF
import Middle.ComposeK.PrimBits.LitsD1

/-! # The environment of `bitsMain`: run 7, in two halves

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K15 k15 from L8 gen_old : bitsA, 5, 15
#ckpt_step L7 l7 from K15 k15 : bitsA, 5, 14

end Middle.Prim.Bits
