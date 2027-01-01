import Hydropus.IO.CodeWordDblRun
import Middle.E2E.RealRelTestData

/-!
# Tests of `#real_fun`

* `mainK` and the functions that it calls (`RealRelTestData.lean`). `main_at` is the premise `RunsAt` of `code_of_runs_word`, at the data of `#io_class`.
* `dbl_at'`: the statement of `dbl_at` (`CodeWordDblRun.lean`), which is there by a proof for this one function.
-/

set_option autoImplicit false

namespace KleeneReal.RelTest
open Lean Hydropus.IO Hydropus.IO.Instance
open NaturalModel.E4.Gen.Mach (classP)

#real_fun X := Nat.add halfK upK sumK mainK

theorem main_ev : Ev (.const ``mainK .nil) (.arr (.nat X.natD.ctors) fun _ => .nat X.natD.ctors) mainK := X.KleeneReal.RelTest.mainK

theorem main_at : RunsAt (classP (modelView ex.model) (modelNames ex.model)) (.const ``mainK .nil) mainK := by
  rw [show classP (modelView ex.model) (modelNames ex.model) = X.P by krfl]
  exact .of_runsTo (.of_ev (by krfl) (fun _ => by krfl) main_ev)

#real_decls D := double
#real_fun D := Nat.add double

theorem dbl_at' : RunsAt dblP dblU.src.e (fun x => x + x) := by
  rw [show dblP = D.P by krfl, show dblU.src.e = .const ``double .nil by krfl]
  exact .of_runsTo (.of_ev (by krfl) (fun _ => by krfl) D.Hydropus.IO.Instance.double)

/-- info: 'KleeneReal.RelTest.main_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_at
/-- info: 'KleeneReal.RelTest.dbl_at'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dbl_at'

#guard mainK 0 == 0 && mainK 10 == 10 && halfK 3 100 == 3

end KleeneReal.RelTest
