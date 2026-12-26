import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgement 3

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

theorem gcd3 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 3)) 300 gen_gcdA.props.2 3) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
