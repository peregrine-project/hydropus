import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimBits.Prog

/-! # The environment of `bitsMain`: the literals 4 and 3

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit L4 : bitsA, 10, 4
#ckpt_lit L3 : bitsA, 10, 3

end Middle.Prim.Bits
