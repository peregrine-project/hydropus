import Middle.ComposeK.Iface18.EnvRB.Gen3

/-! # The environment of `rbLtMain`: runs 3 and 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step R3 r3 from R4 r4 : rbP, 10, 3
#ckpt_step R2 r2 from R3 r3 : rbP, 10, 2

end Middle.ComposeK.Iface18
