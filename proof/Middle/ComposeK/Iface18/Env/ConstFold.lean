import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Iface18.Env.ConstFoldHook
import Middle.ComposeK.Iface18.Env.ConstFoldVal
import Middle.ComposeK.Iface18.EnvCF.Ops
import Middle.ComposeK.Iface18.EnvCF.Rest

/-! # The checks at `constFoldMain 1`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

set_option Elab.async false

theorem cf_ops : OpsAt K0.E gen_cfP.props.2 K0.B :=
  ⟨cf_all, cf_ble, cf_add, cf_beq, cf_sub, cf_mul, cf_shl, cf_rest, fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact cf_decEq
    · exact cf_decLt
    · exact cf_decLe⟩

theorem cf_env : EnvOk cfP K0 :=
  ⟨gen_cfP, cf_names, cf_pre, ⟨cf_sigma, cf_ops, cf_fo, cf_types⟩⟩

theorem cf_front : frontCHB cfP = true := by decide +kernel
theorem cf_run : (runKE 3 cfP).isSome = true := by decide +kernel

theorem constFold_test : TestOn cf_env cfP.e 4 := ⟨cf_main, cf_hook, cf_value, cf_front, cf_run⟩

end Middle.ComposeK.Iface18
