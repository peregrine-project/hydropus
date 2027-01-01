import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.RestB -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: `Nat.decEq`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_decEq_prop : decPart U0.E U0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 U0.E gen_rsP.props.2 U0.B (pDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem rs_decEq_pf : decPart U0.E U0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 U0.E gen_rsP.props.2 U0.B (hDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem rs_decEq_eqn : decPart U0.E U0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN _ =>
    eqnB 300 300 U0.E gen_rsP.props.2 U0.B ηN ``Nat.decEq) = true := by decide +kernel

theorem rs_decEq : DecAt U0.E gen_rsP.props.2 U0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨rs_decEq_prop, rs_decEq_pf, rs_decEq_eqn⟩

end Middle.ComposeK.Iface19
