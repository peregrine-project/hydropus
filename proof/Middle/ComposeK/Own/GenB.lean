import Middle.ComposeK.Own.GenA

/-! # The environment of `listMain`: runs 2 to 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L2 l2 from L3 l3 : listMainS, 10, 2
#ckpt_step L1 l1 from L2 l2 : listMainS, 10, 1
#ckpt_step L0 l0 from L1 l1 : listMainS, 10, 0

end Middle.ComposeK.Own
