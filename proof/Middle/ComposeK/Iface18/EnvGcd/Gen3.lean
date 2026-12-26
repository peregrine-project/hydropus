import Middle.ComposeK.Iface18.EnvGcd.Gen2

/-! # The environment of `gcdMain`: runs 4 to 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step D4 d4 from D5 d5 : gcdA, 10, 4
#ckpt_step D3 d3 from D4 d4 : gcdA, 10, 3
#ckpt_step D2 d2 from D3 d3 : gcdA, 10, 2

end Middle.ComposeK.Iface18
