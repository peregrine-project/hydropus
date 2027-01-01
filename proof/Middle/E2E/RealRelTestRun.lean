import Middle.E2E.RealRelTestEval

/-!
# The source of the evaluator computes the evaluator

`urun_ev`: for each fuel and each job, the source of `urun` gives a representation of the value of `urun`. The functions that it calls come first.
`evalM_at` is the premise `RunsTo` of the end theorems for the program `evalM`.
-/

set_option autoImplicit false

namespace KleeneReal.RelTest
open Lean

#real_fun U := Nat.add Nat.pred Nat.sub Nat.mul Nat.ble Nat.beq subIf modF modN
#real_fun U := Op.f BOp.f UEnv.get UVal.succ UVal.op UVal.cmp
#real_fun U := urunB urun litOf evalM

theorem urun_ev : Ev (.const ``urun .nil)
    (.arr (.nat U.natD.ctors) fun _ => .arr U.Rep.KleeneReal.RelTest.UJob fun _ => .option rfl rfl U.Rep.KleeneReal.RelTest.UVal) urun :=
  U.KleeneReal.RelTest.urun

theorem evalM_at : RunsTo U.P ``evalM evalM := .of_ev (by krfl) (fun _ => by krfl) U.KleeneReal.RelTest.evalM

/-- info: 'KleeneReal.RelTest.urun_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms urun_ev
/-- info: 'KleeneReal.RelTest.evalM_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalM_at

#guard evalM 3 == 0 && evalM 9 == 42

end KleeneReal.RelTest
