import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvRB.Gen5

/-! # The environment of `rbLtMain`: the comparisons

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem rb_decEq :
    DecAt R0.E gen_rbP.props.2 R0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem rb_decLt_prop : decPart R0.E R0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 R0.E gen_rbP.props.2 R0.B (pDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel
theorem rb_decLt_pf : decPart R0.E R0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 R0.E gen_rbP.props.2 R0.B (hDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel
theorem rb_decLt_eqn : decPart R0.E R0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN _ =>
    eqnB 300 300 R0.E gen_rbP.props.2 R0.B ηN ``Nat.decLt) = true := by decide +kernel

theorem rb_decLt :
    DecAt R0.E gen_rbP.props.2 R0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨rb_decLt_prop, rb_decLt_pf, rb_decLt_eqn⟩

theorem rb_decLe_prop : decPart R0.E R0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 R0.E gen_rbP.props.2 R0.B (pDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem rb_decLe_pf : decPart R0.E R0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 R0.E gen_rbP.props.2 R0.B (hDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem rb_decLe_eqn : decPart R0.E R0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN _ =>
    eqnB 300 300 R0.E gen_rbP.props.2 R0.B ηN ``Nat.decLe) = true := by decide +kernel

theorem rb_decLe : DecAt R0.E gen_rbP.props.2 R0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨rb_decLe_prop, rb_decLe_pf, rb_decLe_eqn⟩

end Middle.ComposeK.Iface18
