import Middle.ComposeK.PrimP1.Gcd.DecLtE

/-! # The environment of `gcdMain`: `Nat.decLt`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_decLt_prop : decPart D0.E D0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (pDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel
theorem gcd_decLt_pf : decPart D0.E D0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (hDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel

theorem gcd_decLt :
    DecAt D0.E gen_gcdA.props.2 D0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨gcd_decLt_prop, gcd_decLt_pf, gcd_decLt_eqn⟩

end Middle.Prim.Gcd
