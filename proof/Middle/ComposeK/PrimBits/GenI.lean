import Middle.ComposeK.PrimBits.GenH
import Middle.ComposeK.PrimBits.LitsD2

/-! # The environment of `bitsMain`: run 5, in two halves

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K11 k11 from L6 l6 : bitsA, 5, 11
#ckpt_step L5 l5 from K11 k11 : bitsA, 5, 10

end Middle.Prim.Bits
