import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Iface18.Env.Dec
import Middle.ComposeK.Iface18.Env.DecLt
import Middle.ComposeK.Iface18.Env.Ops
import Middle.ComposeK.Iface18.Env.Rest

/-!
# The compiler theorem at every main term over the small programs that compare

The checks of the environment are done once (`Env/`). `cmp_value_of`: for a main term `e` it remains to check
that `e` translates and has a type (`TestOn.main`), the hook, the value, the front's checks and the compiler's
run.

Counterpart: none.
-/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

theorem cmp_ops : OpsAt G0.E gen_cmpP.props.2 G0.B :=
  ⟨ops_all, ops_ble, ops_add, ops_beq, ops_sub, ops_mul, ops_shl, ops_rest, fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact decEq_ok
    · exact decLt_ok
    · exact decLe_ok⟩

theorem cmp_env : EnvOk cmpP G0 :=
  ⟨gen_cmpP, cmp_names, cmp_pre, ⟨cmp_sigma, cmp_ops, cmp_fo, cmp_types⟩⟩

/-- **The compiler theorem at `e`, with the value `n`.** Counterpart: none. -/
theorem cmp_value_of {e : Lean.Expr} {n : Nat} (h : TestOn cmp_env e n) : LeanVeirValue (cmpS e) 3 n :=
  value_of_test rfl h

end Middle.ComposeK.Iface18
