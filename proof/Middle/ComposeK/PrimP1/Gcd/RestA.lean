import EraseProof.MachineEnv.Binds
import EraseProof.MachineEnv.Sigma
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: the names, the earlier definitions, the bindings

`EnvGcd/Rest.lean` of `Iface18` in three modules. Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.ProgModel.Gen
open Middle.FrontProg.EnvLit Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_names : viewNamesB gcdA.view gcdA.names = true := by decide +kernel
theorem gcd_pre :
    (preDefsCheck 300 300 D0.E D0.B gen_gcdA.props.2 gcdA.view gcdA.cfg gcdA.P).toBool = true := by
  decide +kernel
theorem gcd_sigma : (machineSigmaB gcdA.view gcdA.cfg gcdA.P && natBindsB D0.B && boolBindsB D0.B &&
    boolNPB D0.E D0.B) = true := by decide +kernel

end Middle.Prim.Gcd
