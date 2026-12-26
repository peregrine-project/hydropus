import Middle.ComposeK.Iface19.EnvCB.Gen4b

/-! # The environment of the benchmark `const_fold`: run 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#cut_step J0 j0 from J1 j1 : cbP, 10, []

/-- **The environment of the benchmark `const_fold`.** -/
theorem gen_cbP : OkAt cbP.P J0 := j0

end Middle.ComposeK.Iface19
