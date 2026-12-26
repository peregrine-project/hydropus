import Middle.ComposeK.Iface18.EnvGcd.Gen1

/-! # The environment of `gcdMain`: runs 7 to 5

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step D7 d7 from D8 d8 : gcdA, 10, 7
#ckpt_step D6 d6 from D7 d7 : gcdA, 10, 6
#ckpt_step D5 d5 from D6 d6 : gcdA, 10, 5

end Middle.ComposeK.Iface18
