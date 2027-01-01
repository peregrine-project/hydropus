import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The environment of the benchmark `const_fold`: the comparisons

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem cb_decEq_prop : decPart J0.E J0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 J0.E gen_cbP.props.2 J0.B (pDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem cb_decEq_pf : decPart J0.E J0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 J0.E gen_cbP.props.2 J0.B (hDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem cb_decEq_eqn : decPart J0.E J0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN _ =>
    eqnB 300 300 J0.E gen_cbP.props.2 J0.B ηN ``Nat.decEq) = true := by decide +kernel

theorem cb_decEq : DecAt J0.E gen_cbP.props.2 J0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨cb_decEq_prop, cb_decEq_pf, cb_decEq_eqn⟩

theorem cb_decLt :
    DecAt J0.E gen_cbP.props.2 J0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cb_decLe : DecAt J0.E gen_cbP.props.2 J0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface19
