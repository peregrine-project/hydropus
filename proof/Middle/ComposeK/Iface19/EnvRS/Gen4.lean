import Middle.ComposeK.Iface19.EnvRS.Gen3

/-! # The environment of the benchmark `rbmap_beans`: runs 10 and 9

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step U10 u10 from U11 u11 : rsP, 10, 10
#ckpt_step U9 u9 from U10 u10 : rsP, 10, 9

end Middle.ComposeK.Iface19
