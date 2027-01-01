import EraseProof.MachineEnv.Binds
import EraseProof.MachineEnv.Sigma
import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: the names, the main term, the hook and the value

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.EnvLit Middle.FrontProg.Closed

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem arity_names : viewNamesB arityA.view arityA.names = true := by decide +kernel
theorem arity_pre :
    (preDefsCheck 300 300 L0.E L0.B gen_arityA.props.2 arityA.view arityA.cfg arityA.P).toBool = true := by
  decide +kernel
theorem arity_sigma : (machineSigmaB arityA.view arityA.cfg arityA.P && natBindsB L0.B && boolBindsB L0.B &&
    boolNPB L0.E L0.B) = true := by decide +kernel
theorem arity_main : mainB 300 300 L0.E L0.B gen_arityA.props.2 arityA.e = true := by decide +kernel
theorem arity_hook : hookOn arityA L0.ζ L0.E gen_arityA.props.2 L0.B = true := by decide +kernel
theorem arity_value : evalOn arityA 400 59 L0.ζ L0.E gen_arityA.props.2 L0.B = true := by decide +kernel

end Middle.Prim.Arity
