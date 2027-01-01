import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvRS.Gen
import Middle.ComposeK.Iface19.EnvRS.DecLe -- only for the order (memory), see `OpsModH`

/-! # The environment of the benchmark `rbmap_beans`: `Nat.decLt`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem rs_decLt :
    DecAt U0.E gen_rsP.props.2 U0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface19
