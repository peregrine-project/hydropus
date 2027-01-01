import Hydropus.Entry.TotalOneTest

/-! `Nat.add`, two arguments and no replaced function: the premises on the program, and `1 + 2 = 3`. The arguments are on the stack in reverse order. -/

open Lean Hydropus.Entry Hydropus.Entry.TotalOneTest

run_elab withoutModifyingEnv do
  let D ← dataOf (.const ``Nat.add .nil)
  checkProgram D false
  checkCall D (some [.num 1, .num 2]) (some (.num 3)) (some (.num 4))
