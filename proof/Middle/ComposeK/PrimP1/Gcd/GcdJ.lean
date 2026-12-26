import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgement 9

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

theorem gcd9 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 9)) 300 gen_gcdA.props.2 9) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
