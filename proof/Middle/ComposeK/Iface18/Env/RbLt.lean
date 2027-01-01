import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Iface18.Env.RbLtHook
import Middle.ComposeK.Iface18.Env.RbLtVal
import Middle.ComposeK.Iface18.EnvRB.Dec
import Middle.ComposeK.Iface18.EnvRB.Ops
import Middle.ComposeK.Iface18.EnvRB.Rest

/-! # The checks at `rbLtMain 2`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

set_option Elab.async false

theorem rb_ops : OpsAt R0.E gen_rbP.props.2 R0.B :=
  ⟨rb_all, rb_ble, rb_add, rb_beq, rb_sub, rb_mul, rb_shl, rb_rest, fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact rb_decEq
    · exact rb_decLt
    · exact rb_decLe⟩

theorem rb_env : EnvOk rbP R0 :=
  ⟨gen_rbP, rb_names, rb_pre, ⟨rb_sigma, rb_ops, rb_fo, rb_types⟩⟩

theorem rb_front : frontCHB rbP = true := by decide +kernel
theorem rb_run : (runKE 3 rbP).isSome = true := by decide +kernel

theorem rbLt_test : TestOn rb_env rbP.e 3 := ⟨rb_main, rb_hook, rb_value, rb_front, rb_run⟩

end Middle.ComposeK.Iface18
