import Middle.ComposeK.Iface18.EnvRB.Lits

/-! # The environment of `rbLtMain`: runs 10 to 8

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base R10 r10 : rbP, 10, 10
#ckpt_step R9 r9 from R10 r10 : rbP, 10, 9
#ckpt_step R8 r8 from R9 r9 : rbP, 10, 8

end Middle.ComposeK.Iface18
