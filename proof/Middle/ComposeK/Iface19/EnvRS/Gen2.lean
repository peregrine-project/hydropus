import Middle.ComposeK.Iface19.EnvRS.Gen1

/-! # The environment of the benchmark `rbmap_beans`: runs 14 and 13

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step U14 u14 from U15 u15 : rsP, 10, 14
#ckpt_step U13 u13 from U14 u14 : rsP, 10, 13

end Middle.ComposeK.Iface19
