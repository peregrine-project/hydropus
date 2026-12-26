import Middle.ComposeK.Iface19.EnvCB.Gen1

/-! # The environment of the benchmark `const_fold`: runs 5 and 4

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#cut_step J5 j5 from J6 j6 : cbP, 10, [10, 10, 10, 5, 5, 10]
#cut_step J4 j4 from J5 j5 : cbP, 10, [10, 10, 5, 5, 10]

end Middle.ComposeK.Iface19
