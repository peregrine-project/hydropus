import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgements 1 and 2

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem mod1 : modEqOn (modJS (stops% D0.B (modStops 1)) 300 gen_gcdA.props.2 1) D0.B = true := by
  decide +kernel
theorem mod2 : modEqOn (modJS (stops% D0.B (modStops 2)) 300 gen_gcdA.props.2 2) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
