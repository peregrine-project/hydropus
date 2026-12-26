import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgements 14 to 17

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd14 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 14)) 300 gen_gcdA.props.2 14) D0.E D0.B = true := by
  decide +kernel
theorem gcd15 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 15)) 300 gen_gcdA.props.2 15) D0.E D0.B = true := by
  decide +kernel
theorem gcd16 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 16)) 300 gen_gcdA.props.2 16) D0.E D0.B = true := by
  decide +kernel
theorem gcd17 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 17)) 300 gen_gcdA.props.2 17) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
