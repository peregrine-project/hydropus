import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgements 12 to 14

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem mod12 : modEqOn (modJS (stops% D0.B (modStops 12)) 300 gen_gcdA.props.2 12) D0.B = true := by
  decide +kernel
theorem mod13 : modEqOn (modJS (stops% D0.B (modStops 13)) 300 gen_gcdA.props.2 13) D0.B = true := by
  decide +kernel
theorem mod14 : modEqOn (modJS (stops% D0.B (modStops 14)) 300 gen_gcdA.props.2 14) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
