import Middle.ComposeK.Iface18.EnvGcd.Lits

/-! # The environment of `gcdMain`: runs 11 to 8

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base D11 d11 : gcdA, 10, 11
#ckpt_step D10 d10 from D11 d11 : gcdA, 10, 10
#ckpt_step D9 d9 from D10 d10 : gcdA, 10, 9
#ckpt_step D8 d8 from D9 d9 : gcdA, 10, 8

end Middle.ComposeK.Iface18
