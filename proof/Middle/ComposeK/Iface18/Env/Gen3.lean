import Middle.ComposeK.Iface18.Env.Gen2

/-! # The environment of the small programs that compare: runs 7 and 6

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step G7 g7 from G8 g8 : cmpP, 10, 7
#ckpt_step G6 g6 from G7 g7 : cmpP, 10, 6

end Middle.ComposeK.Iface18
