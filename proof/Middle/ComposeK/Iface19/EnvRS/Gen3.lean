import Middle.ComposeK.Iface19.EnvRS.Gen2

/-! # The environment of the benchmark `rbmap_beans`: runs 12 and 11

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step U12 u12 from U13 u13 : rsP, 10, 12
#ckpt_step U11 u11 from U12 u12 : rsP, 10, 11

end Middle.ComposeK.Iface19
