import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimBits.Prog

/-! # The environment of `bitsMain`: the literals 13 to 11

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit L13 : bitsA, 10, 13
#ckpt_lit L12 : bitsA, 10, 12
#ckpt_lit L11 : bitsA, 10, 11

end Middle.Prim.Bits
