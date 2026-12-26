import Middle.ComposeK.Iface18.EnvGcd.Gen4
import Middle.ComposeK.PrimP1.GcdSplit

/-! # The environment of `gcdMain`: `Nat.gcd`, judgements 5 and 10

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd5 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 5)) 300 gen_gcdA.props.2 5) D0.E D0.B = true := by
  decide +kernel
theorem gcd10 : gcdEqOn (gcdJ (stops% D0.B (gcdStops 10)) 300 gen_gcdA.props.2 10) D0.E D0.B = true := by
  decide +kernel

end Middle.Prim.Gcd
