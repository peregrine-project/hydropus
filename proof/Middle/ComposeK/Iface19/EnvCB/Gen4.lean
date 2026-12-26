import Middle.ComposeK.Iface19.EnvCB.Gen3

/-! # The environment of the benchmark `const_fold`: the first half of run 1

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#cut_step J1a j1a from J2 j2 : cbP, 5, [5, 10]

end Middle.ComposeK.Iface19
