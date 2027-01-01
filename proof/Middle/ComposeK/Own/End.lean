import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Own.Ops
import Middle.ComposeK.Own.Rest
import Middle.ComposeK.Own.Run
import Middle.ComposeK.Own.Val

/-!
# The compiler theorem at a program with `List.map` and `++`

`lean_veir_list`: the program `listMain_own 2`, the copy of `listMain 2` with an η-expanded `++`. It uses
Lean's own `List.map` and `List.append`, which on Lean 4.37 have no compiled companion. The front compiles them through the theorems `f.eq_def`
(`Middle/FrontProg/EqDef.lean`). The statement `LeanVeirValue` is the one of the other instances: the rule
adds no premise.

Counterpart: none (a test program).
-/

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface18

theorem ls_env : EnvOk listMainS L0 :=
  ⟨gen_listS, ls_names, ls_pre, ⟨ls_sigma, ls_ops, ls_fo, ls_types⟩⟩

/-- **`listMain_own 2` has the value `8`**, in Lean and in VeIR. -/
theorem lean_veir_list : LeanVeirValue listMainS 3 8 :=
  value_of_test (h := ls_env) rfl ⟨ls_main, ls_hook, ls_value, ls_front, ls_run⟩

/-- The program of the theorem is the user's: `listMain_own_eq`, proved by `#own_prog`. -/
theorem listMain_value : listMain 2 = listMain_own 2 ∧ listMain 2 = 8 :=
  ⟨congrFun listMain_own_eq 2, by decide⟩

/-- info: 'Middle.ComposeK.Own.lean_veir_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lean_veir_list

end Middle.ComposeK.Own
