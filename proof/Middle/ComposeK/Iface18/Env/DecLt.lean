import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.Env.Gen6

/-! # The environment of the small programs that compare: `Nat.decLt`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem decLt_prop : decPart G0.E G0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (pDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel
theorem decLt_pf : decPart G0.E G0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN h =>
    typedB 300 300 G0.E gen_cmpP.props.2 G0.B (hDec ``Nat.decLt) (tyP3 ηN h)) = true := by decide +kernel
theorem decLt_eqn : decPart G0.E G0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN _ =>
    eqnB 300 300 G0.E gen_cmpP.props.2 G0.B ηN ``Nat.decLt) = true := by decide +kernel

theorem decLt_ok :
    DecAt G0.E gen_cmpP.props.2 G0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨decLt_prop, decLt_pf, decLt_eqn⟩

end Middle.ComposeK.Iface18
