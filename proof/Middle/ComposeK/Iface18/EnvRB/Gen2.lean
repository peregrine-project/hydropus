import Middle.ComposeK.Iface18.EnvRB.Gen1

/-! # The environment of `rbLtMain`: runs 7 and 6

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step R7 r7 from R8 r8 : rbP, 10, 7
#ckpt_step R6 r6 from R7 r7 : rbP, 10, 6

end Middle.ComposeK.Iface18
