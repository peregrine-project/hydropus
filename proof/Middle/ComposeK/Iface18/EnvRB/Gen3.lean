import Middle.ComposeK.Iface18.EnvRB.Gen2

/-! # The environment of `rbLtMain`: runs 5 and 4

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step R5 r5 from R6 r6 : rbP, 10, 5
#ckpt_step R4 r4 from R5 r5 : rbP, 10, 4

end Middle.ComposeK.Iface18
