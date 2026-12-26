import Middle.ComposeK.Iface18.Env.Gen4

/-! # The environment of the small programs that compare: runs 3 and 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step G3 g3 from G4 g4 : cmpP, 10, 3
#ckpt_step G2 g2 from G3 g3 : cmpP, 10, 2

end Middle.ComposeK.Iface18
