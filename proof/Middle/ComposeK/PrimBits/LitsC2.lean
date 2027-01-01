import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimBits.Prog

/-! # The environment of `bitsMain`: the literal 0, the whole environment

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit L0 : bitsA, 10, 0

end Middle.Prim.Bits
