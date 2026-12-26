import Middle.ComposeK.PrimP1.Log2.LitsA

/-! # The environment of `log2Main`: runs 8 to 5

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base L8 l8 : log2A, 10, 8
#ckpt_step L7 l7 from L8 l8 : log2A, 10, 7
#ckpt_step L6 l6 from L7 l7 : log2A, 10, 6
#ckpt_step L5 l5 from L6 l6 : log2A, 10, 5

end Middle.Prim.Log2
