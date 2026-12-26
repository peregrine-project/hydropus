import Middle.ComposeK.Iface19.EnvCB.Gen2

/-! # The environment of the benchmark `const_fold`: runs 3 and 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#cut_step J3 j3 from J4 j4 : cbP, 10, [10, 5, 5, 10]
#cut_step J2 j2 from J3 j3 : cbP, 10, [5, 5, 10]

end Middle.ComposeK.Iface19
