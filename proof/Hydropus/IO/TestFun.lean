import Hydropus.IO.Test

/-! # Tests: functions `Nat → Nat`, compiled once and run at several inputs -/

namespace Hydropus.IO.Test

#eval checkPure ``fTwo ((list 3 id).map fun x => (.app .main (.num x), fTwo x))
#eval checkPure ``fPair ((list 3 id).map fun x => (.app .main (.num x), fPair x))
#eval checkFun ``fTwo fTwo (list 3 (· * 1000))
#eval checkFun ``fConst fConst (list 2 id)
#eval checkFun ``fSucc fSucc (list 2 id)
#eval checkFun ``fPart fPart (list 3 id)
#eval checkFun ``fIter fIter (list 5 (· * 3))
#eval checkFun ``fBranch fBranch (list 6 id)
#eval checkFun ``fPair fPair (list 4 id)

open Lean in
/-- **The premise `plainB` excludes `Nat.succ` itself**, a constant of the type `Nat → Nat`, although its λpure program is right. `fSucc` passes. -/
def checkPlain : CoreM Unit := do
  let s ← (sourceOf {} (mkConst ``Nat.succ)).run'
  unless isFunB s.user && !plainB s.src do throwError "`Nat.succ` passes"
  let .ok ds := kernelPure ({} : Config).route.box s.src | throwError "`Nat.succ` is refused"
  unless (list 3 id).all fun x => pureNum? ds 3000 (.app .main (.num x)) = some (x + 1) do throwError "`Nat.succ` is wrong"
#eval checkPlain

end Hydropus.IO.Test
