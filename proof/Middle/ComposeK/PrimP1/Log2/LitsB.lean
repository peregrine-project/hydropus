import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimP1.Log2.Prog

/-! # The environment of `log2Main`: the literals 3 to 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

#ckpt_lit L3 : log2A, 10, 3
#ckpt_lit L2 : log2A, 10, 2
#ckpt_lit L1 : log2A, 10, 1
#ckpt_lit L0 : log2A, 10, 0

end Middle.Prim.Log2
