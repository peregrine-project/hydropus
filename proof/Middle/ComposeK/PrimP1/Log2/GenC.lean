import Middle.ComposeK.PrimP1.Log2.GenB

/-! # The environment of `log2Main`: runs 1 and 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L1 l1 from L2 l2 : log2A, 10, 1
#ckpt_step L0 l0 from L1 l1 : log2A, 10, 0

end Middle.Prim.Log2
