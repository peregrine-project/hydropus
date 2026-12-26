import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgements 6 to 8

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd6 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 6)) 300 gen_gcdA.props.2 6) D0.E D0.B = true := by
  decide +kernel
theorem gcd7 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 7)) 300 gen_gcdA.props.2 7) D0.E D0.B = true := by
  decide +kernel
theorem gcd8 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 8)) 300 gen_gcdA.props.2 8) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
