import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvCF.Gen4

/-! # The environment of `constFoldMain`: the comparisons and the other checks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem cf_decEq_prop : decPart K0.E K0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 K0.E gen_cfP.props.2 K0.B (pDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem cf_decEq_pf : decPart K0.E K0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN h =>
    typedB 300 300 K0.E gen_cfP.props.2 K0.B (hDec ``Nat.decEq) (tyP3 ηN h)) = true := by decide +kernel
theorem cf_decEq_eqn : decPart K0.E K0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ (fun ηN _ =>
    eqnB 300 300 K0.E gen_cfP.props.2 K0.B ηN ``Nat.decEq) = true := by decide +kernel

theorem cf_decEq : DecAt K0.E gen_cfP.props.2 K0.B ⟨``Nat.decEq, ``Eq, List.nil⟩ :=
  ⟨cf_decEq_prop, cf_decEq_pf, cf_decEq_eqn⟩

theorem cf_decLt :
    DecAt K0.E gen_cfP.props.2 K0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cf_decLe : DecAt K0.E gen_cfP.props.2 K0.B ⟨``Nat.decLe, ``Nat.le, [``instLENat]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cf_names : viewNamesB cfP.view cfP.names = true := by decide +kernel

theorem cf_pre :
    (preDefsCheck 300 300 K0.E K0.B gen_cfP.props.2 cfP.view cfP.cfg cfP.P).toBool = true := by
  decide +kernel

theorem cf_sigma : (machineSigmaB cfP.view cfP.cfg cfP.P && natBindsB K0.B && boolBindsB K0.B &&
    boolNPB K0.E K0.B) = true := by decide +kernel

theorem cf_fo : foChecksB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel

theorem cf_types :
    EraseProof.Machine.Iface2.opTypesB 300 K0.E gen_cfP.props.2 K0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
