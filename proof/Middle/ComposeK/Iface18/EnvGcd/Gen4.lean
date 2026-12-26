import Middle.ComposeK.Iface18.EnvGcd.Gen3

/-! # The environment of `gcdMain`: runs 1 and 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step D1 d1 from D2 d2 : gcdA, 10, 1
#ckpt_step D0 d0 from D1 d1 : gcdA, 10, 0

theorem gen_gcdA : OkAt gcdA.P D0 := d0

end Middle.ComposeK.Iface18
