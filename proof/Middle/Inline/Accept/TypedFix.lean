import Middle.Inline.Accept.RefsFin
import Middle.Inline.Accept.Scoped
import Middle.Inline.Big.Route

/-!
# The fixed functions pass the check `fnW`

The functions of the module that do not depend on the program: the builtins on numbers, `pg_apply_1`, the reference counts, `pg_arr_inc` and the functions of the number
run-time. Each is evaluated.
-/

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate
open Middle.Inline.Big

namespace Middle.Inline.Accept

variable {on lp : Bool}

theorem prims_W : (natPrimsC.all fun f => [false, true].all fun on => [false, true].all fun lp =>
    fnW (finF on lp ((primLit f).getD default))) = true := by decide +kernel

/-- **A builtin on numbers has `fnW`.** -/
theorem prim_W {f : Lean.Name} (hf : f ∈ natPrimsC) : fnW (finF on lp ((primLit f).getD default)) = true :=
  List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 prims_W f hf) on (by cases on <;> decide)) lp (by cases lp <;> decide)

/-- **`pg_apply_1` has `fnW`.** -/
theorem apply_W : fnW (finF on lp applyRCLit) = true := by cases on <;> cases lp <;> decide +kernel

/-- **The reference counts and `pg_arr_inc` have `fnW`.** -/
theorem counts_W : fnW incFnLit = true ∧ fnW decFnI = true ∧ fnW arrIncFn = true := by decide +kernel

/-- **The functions of the number run-time have `fnW`.** -/
theorem own_W : ((NumAlloc.ownFns ++ Big.ownDecls).all fnW) = true := by decide +kernel

theorem own_nodup : ((NumAlloc.ownFns ++ Big.ownDecls).map (·.name)).Nodup := by decide +kernel

end Middle.Inline.Accept
