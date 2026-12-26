import Middle.ComposeK.Own.Lits

/-! # The environment of `listMain`: runs 6 to 3

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base L6 l6 : listMainS, 10, 6
#ckpt_step L5 l5 from L6 l6 : listMainS, 10, 5
#ckpt_step L4 l4 from L5 l5 : listMainS, 10, 4
#ckpt_step L3 l3 from L4 l4 : listMainS, 10, 3

end Middle.ComposeK.Own
