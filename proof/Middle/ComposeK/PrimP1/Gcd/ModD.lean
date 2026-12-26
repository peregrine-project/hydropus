import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.DivModStop

/-! # The environment of `gcdMain`: `Nat.mod`, judgement 10

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18 Middle.ComposeK.Iface19

namespace Middle.Prim.Gcd

theorem mod10 : modEqOn (modJS (stops% D0.B (modStops 10)) 300 gen_gcdA.props.2 10) D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
