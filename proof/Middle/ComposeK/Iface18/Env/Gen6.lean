import Middle.ComposeK.Iface18.Env.Gen5

/-! # The environment of the small programs that compare: runs 1 and 0

`gen_cmpP`: the generation succeeds on the whole program, with the data of `G0`.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step G1 g1 from G2 g2 : cmpP, 10, 1
#ckpt_step G0 g0 from G1 g1 : cmpP, 10, 0

theorem gen_cmpP : OkAt cmpP.P G0 := g0

end Middle.ComposeK.Iface18
