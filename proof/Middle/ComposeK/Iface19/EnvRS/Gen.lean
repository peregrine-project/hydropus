import Middle.ComposeK.Iface19.EnvRS.Gen12

/-! # The environment of the benchmark `rbmap_beans`: run 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

#ckpt_step U0 u0 from U1 u1 : rsP, 10, 0

/-- **The environment of the benchmark `rbmap_beans`.** -/
theorem gen_rsP : OkAt rsP.P U0 := u0

end Middle.ComposeK.Iface19
