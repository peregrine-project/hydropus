import Middle.ComposeK.Iface19.Cut
import Middle.ComposeK.Iface19.Orc
import Middle.ComposeK.Iface19.ProgsCF

/-! # The environment of the benchmark `const_fold`: the literals and the queries

`J9` to `J2`, `J1a`, `J1`, `J0`: the environment of the program without its newest items, in the sizes that `Cut.lean`
takes, and the table of the conversion checks of the run (`Orc.lean`).

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

#cut_lit J9 : cbP, [10, 10, 10, 10, 10, 10, 10, 5, 5, 10]
#cut_lit J8 : cbP, [10, 10, 10, 10, 10, 10, 5, 5, 10]
#cut_lit J7 : cbP, [10, 10, 10, 10, 10, 5, 5, 10]
#cut_lit J6 : cbP, [10, 10, 10, 10, 5, 5, 10]
#cut_lit J5 : cbP, [10, 10, 10, 5, 5, 10]
#cut_lit J4 : cbP, [10, 10, 5, 5, 10]
#cut_lit J3 : cbP, [10, 5, 5, 10]
#cut_lit J2 : cbP, [5, 5, 10]
#cut_lit J1a : cbP, [5, 10]
#cut_lit J1 : cbP, [10]
#cut_lit J0 : cbP, []

#orc_tab cbQ : cbP, 400

end Middle.ComposeK.Iface19
