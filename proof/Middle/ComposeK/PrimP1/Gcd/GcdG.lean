import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgements 2 and 4

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd2 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 2)) 300 gen_gcdA.props.2 2) D0.E D0.B = true := by
  decide +kernel
theorem gcd4 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 4)) 300 gen_gcdA.props.2 4) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
