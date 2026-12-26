import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgements 15 to 17

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem mod15 : modEqOn (modJS (stops% D0.B (modStops 15)) 300 gen_gcdA.props.2 15) D0.B = true := by
  decide +kernel
theorem mod16 : modEqOn (modJS (stops% D0.B (modStops 16)) 300 gen_gcdA.props.2 16) D0.B = true := by
  decide +kernel
theorem mod17 : modEqOn (modJS (stops% D0.B (modStops 17)) 300 gen_gcdA.props.2 17) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
