import Hydropus.Entry.TotalOneTest

/-! `dbl`, which `@[csimp]` replaces by `dbl2`: the premises on the program, and `dbl 1 = 2` for the function as it is written. -/

open Lean Hydropus.Entry Hydropus.Entry.TotalOneTest

run_elab withoutModifyingEnv do
  let D ← dataOf (.const ``dbl .nil)
  checkProgram D true
  checkCall D (some [.num 1]) (some (.num 2)) (some (.num 3))
