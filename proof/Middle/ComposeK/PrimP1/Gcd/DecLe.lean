import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: `Nat.decLe`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_decLe_prop : decPart D0.E D0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (pDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem gcd_decLe_pf : decPart D0.E D0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (hDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem gcd_decLe_eqn : decPart D0.E D0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN _ =>
    eqnB 300 300 D0.E gen_gcdA.props.2 D0.B ηN ``Nat.decLe) = true := by decide +kernel

theorem gcd_decLe : DecAt D0.E gen_gcdA.props.2 D0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨gcd_decLe_prop, gcd_decLe_pf, gcd_decLe_eqn⟩

end Middle.Prim.Gcd
