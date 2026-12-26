import Middle.ComposeK.Iface18.EnvCF.Gen1

/-! # The environment of `constFoldMain`: runs 6 and 5

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K6 k6 from K7 k7 : cfP, 10, 6
#ckpt_step K5 k5 from K6 k6 : cfP, 10, 5

end Middle.ComposeK.Iface18
