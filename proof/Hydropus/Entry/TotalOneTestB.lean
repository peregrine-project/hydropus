import Hydropus.Entry.TotalOneTest

/-! The class accepts the program of `dbl`, with the names of `TotalOneTestA`. -/

open Lean Hydropus.Entry Hydropus.Entry.TotalOneTest

run_elab withoutModifyingEnv do
  checkClass (← dataOf (.const ``dbl .nil))
