import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimBits.Prog

/-! # The environment of `bitsMain`: the literals 8 and 7

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit L8 : bitsA, 10, 8
#ckpt_lit L7 : bitsA, 10, 7

end Middle.Prim.Bits
