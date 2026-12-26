import Middle.ComposeK.Iface18.EnvCF.Lits

/-! # The environment of `constFoldMain`: runs 9 to 7

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base K9 k9 : cfP, 10, 9
#ckpt_step K8 k8 from K9 k9 : cfP, 10, 8
#ckpt_step K7 k7 from K8 k8 : cfP, 10, 7

end Middle.ComposeK.Iface18
