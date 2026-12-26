import Middle.ComposeK.PrimP1.Log2.GenA
import Middle.ComposeK.PrimP1.Log2.LitsB

/-! # The environment of `log2Main`: runs 4 to 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L4 l4 from L5 l5 : log2A, 10, 4
#ckpt_step L3 l3 from L4 l4 : log2A, 10, 3
#ckpt_step L2 l2 from L3 l3 : log2A, 10, 2

end Middle.Prim.Log2
