import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.Iface19.ProgsRBeans

/-! # The environment of the benchmark `rbmap_beans`: literals 6 to 3

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#ckpt_lit U6 : rsP, 10, 6
#ckpt_lit U5 : rsP, 10, 5
#ckpt_lit U4 : rsP, 10, 4
#ckpt_lit U3 : rsP, 10, 3

end Middle.ComposeK.Iface19
