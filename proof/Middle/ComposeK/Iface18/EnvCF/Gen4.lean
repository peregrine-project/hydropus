import Middle.ComposeK.Iface18.EnvCF.Gen3

/-! # The environment of `constFoldMain`: runs 1 and 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step K1 k1 from K2 k2 : cfP, 10, 1
#ckpt_step K0 k0 from K1 k1 : cfP, 10, 0

theorem gen_cfP : OkAt cfP.P K0 := k0

end Middle.ComposeK.Iface18
