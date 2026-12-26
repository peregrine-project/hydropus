import Middle.ComposeK.PrimBits.GenN

/-! # The environment of `bitsMain`: run 0, second half

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#lit_step L0 l0 from K1 k1 : bitsA, 5, 0

end Middle.Prim.Bits
