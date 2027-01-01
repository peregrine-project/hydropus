import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimBits.Prog

/-! # The environment of `bitsMain`: the literals 6 and 5

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit L6 : bitsA, 10, 6
#ckpt_lit L5 : bitsA, 10, 5

end Middle.Prim.Bits
