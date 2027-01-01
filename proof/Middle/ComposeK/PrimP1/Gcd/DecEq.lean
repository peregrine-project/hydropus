import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: `Nat.decEq`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_decEq_prop : decPart D0.E D0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (pDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem gcd_decEq_pf : decPart D0.E D0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 D0.E gen_gcdA.props.2 D0.B (hDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem gcd_decEq_eqn : decPart D0.E D0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN _ =>
    eqnB 300 300 D0.E gen_gcdA.props.2 D0.B ηN ``Nat.decEq) = true := by decide +kernel

theorem gcd_decEq : DecAt D0.E gen_gcdA.props.2 D0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨gcd_decEq_prop, gcd_decEq_pf, gcd_decEq_eqn⟩

end Middle.Prim.Gcd
