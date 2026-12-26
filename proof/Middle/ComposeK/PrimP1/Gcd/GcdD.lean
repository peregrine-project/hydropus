import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgements 11 to 13

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd11 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 11)) 300 gen_gcdA.props.2 11) D0.E D0.B = true := by
  decide +kernel
theorem gcd12 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 12)) 300 gen_gcdA.props.2 12) D0.E D0.B = true := by
  decide +kernel
theorem gcd13 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 13)) 300 gen_gcdA.props.2 13) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
