import Middle.ComposeK.Iface18.EnvRB.Gen4

/-! # The environment of `rbLtMain`: runs 1 and 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step R1 r1 from R2 r2 : rbP, 10, 1
#ckpt_step R0 r0 from R1 r1 : rbP, 10, 0

theorem gen_rbP : OkAt rbP.P R0 := r0

end Middle.ComposeK.Iface18
