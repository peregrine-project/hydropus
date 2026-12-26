import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgements 3 to 5

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem mod3 : modEqOn (modJS (stops% D0.B (modStops 3)) 300 gen_gcdA.props.2 3) D0.B = true := by
  decide +kernel
theorem mod4 : modEqOn (modJS (stops% D0.B (modStops 4)) 300 gen_gcdA.props.2 4) D0.B = true := by
  decide +kernel
theorem mod5 : modEqOn (modJS (stops% D0.B (modStops 5)) 300 gen_gcdA.props.2 5) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
