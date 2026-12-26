import Middle.ComposeK.Iface18.Env.Gen1

/-! # The environment of the small programs that compare: runs 9 and 8

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step G9 g9 from G10 g10 : cmpP, 10, 9
#ckpt_step G8 g8 from G9 g9 : cmpP, 10, 8

end Middle.ComposeK.Iface18
