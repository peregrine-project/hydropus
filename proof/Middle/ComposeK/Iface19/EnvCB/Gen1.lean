import Middle.ComposeK.Iface19.EnvCB.Lits

/-! # The environment of the benchmark `const_fold`: runs 9 to 6

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

#cut_base J9 j9 : cbP, [10, 10, 10, 10, 10, 10, 10, 5, 5, 10]
#cut_step J8 j8 from J9 j9 : cbP, 10, [10, 10, 10, 10, 10, 10, 5, 5, 10]
#cut_step J7 j7 from J8 j8 : cbP, 10, [10, 10, 10, 10, 10, 5, 5, 10]
#cut_step J6 j6 from J7 j7 : cbP, 10, [10, 10, 10, 10, 5, 5, 10]

end Middle.ComposeK.Iface19
