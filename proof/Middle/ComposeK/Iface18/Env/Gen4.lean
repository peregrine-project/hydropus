import Middle.ComposeK.Iface18.Env.Gen3

/-! # The environment of the small programs that compare: runs 5 and 4

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step G5 g5 from G6 g6 : cmpP, 10, 5
#ckpt_step G4 g4 from G5 g5 : cmpP, 10, 4

end Middle.ComposeK.Iface18
