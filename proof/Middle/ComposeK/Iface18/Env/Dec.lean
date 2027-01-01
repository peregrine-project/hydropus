import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.Env.Gen6

/-! # The environment of the small programs that compare: `Nat.decEq` and `Nat.decLe`

The tests of `decOpB` on the literal `G0`, in a run each (`DecAt`).

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem decEq_prop : decPart G0.E G0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (pDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem decEq_pf : decPart G0.E G0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (hDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem decEq_eqn : decPart G0.E G0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN _ =>
    eqnB 300 300 G0.E gen_cmpP.props.2 G0.B ηN ``Nat.decEq) = true := by decide +kernel

theorem decEq_ok : DecAt G0.E gen_cmpP.props.2 G0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨decEq_prop, decEq_pf, decEq_eqn⟩

theorem decLe_prop : decPart G0.E G0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (pDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem decLe_pf : decPart G0.E G0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (hDec ``Nat.decLe) (tyP3 ηN h)) = true := by decide +kernel
theorem decLe_eqn : decPart G0.E G0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ (fun ηN _ =>
    eqnB 300 300 G0.E gen_cmpP.props.2 G0.B ηN ``Nat.decLe) = true := by decide +kernel

theorem decLe_ok : DecAt G0.E gen_cmpP.props.2 G0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨decLe_prop, decLe_pf, decLe_eqn⟩

end Middle.ComposeK.Iface18
