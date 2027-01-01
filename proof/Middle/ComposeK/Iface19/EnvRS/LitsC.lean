import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.Iface19.ProgsRBeans

/-! # The environment of the benchmark `rbmap_beans`: literals 2 to 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#ckpt_lit U2 : rsP, 10, 2
#ckpt_lit U1 : rsP, 10, 1
#ckpt_lit U0 : rsP, 10, 0

end Middle.ComposeK.Iface19
