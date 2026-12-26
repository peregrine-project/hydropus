import Middle.ComposeK.Iface19.EnvCB.Gen4

/-! # The environment of the benchmark `const_fold`: the second half of run 1

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#cut_step J1 j1 from J1a j1a : cbP, 5, [10]

end Middle.ComposeK.Iface19
