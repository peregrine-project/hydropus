import Middle.ComposeK.Iface19.EnvRS.LitsA

/-! # The environment of the benchmark `rbmap_beans`: runs 17 to 15

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base U17 u17 : rsP, 10, 17
#ckpt_step U16 u16 from U17 u17 : rsP, 10, 16
#ckpt_step U15 u15 from U16 u16 : rsP, 10, 15

end Middle.ComposeK.Iface19
