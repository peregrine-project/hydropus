import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgement 0

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

theorem mod0 : modEqOn (modJS (stops% D0.B (modStops 0)) 300 gen_gcdA.props.2 0) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
