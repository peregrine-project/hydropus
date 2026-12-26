import Middle.ComposeK.Iface18.EnvCF.Gen2

/-! # The environment of `constFoldMain`: runs 4 to 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K4 k4 from K5 k5 : cfP, 10, 4
#ckpt_step K3 k3 from K4 k4 : cfP, 10, 3
#ckpt_step K2 k2 from K3 k3 : cfP, 10, 2

end Middle.ComposeK.Iface18
