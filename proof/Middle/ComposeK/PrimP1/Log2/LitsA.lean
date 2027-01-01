import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimP1.Log2.Prog

/-! # The environment of `log2Main`: the literals 8 to 4

As `Iface18/EnvGcd/Lits.lean`, in two modules. Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

#ckpt_lit L8 : log2A, 10, 8
#ckpt_lit L7 : log2A, 10, 7
#ckpt_lit L6 : log2A, 10, 6
#ckpt_lit L5 : log2A, 10, 5
#ckpt_lit L4 : log2A, 10, 4

end Middle.Prim.Log2
