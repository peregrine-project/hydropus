import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgements 6 to 9 and 11

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem mod6 : modEqOn (modJS (stops% D0.B (modStops 6)) 300 gen_gcdA.props.2 6) D0.B = true := by
  decide +kernel
theorem mod7 : modEqOn (modJS (stops% D0.B (modStops 7)) 300 gen_gcdA.props.2 7) D0.B = true := by
  decide +kernel
theorem mod8 : modEqOn (modJS (stops% D0.B (modStops 8)) 300 gen_gcdA.props.2 8) D0.B = true := by
  decide +kernel
theorem mod9 : modEqOn (modJS (stops% D0.B (modStops 9)) 300 gen_gcdA.props.2 9) D0.B = true := by
  decide +kernel
theorem mod11 : modEqOn (modJS (stops% D0.B (modStops 11)) 300 gen_gcdA.props.2 11) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
