import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Accept

/-!
# The pass `push`

If the body of a join point applies its parameter, and the jumps pass functions, then the application moves to the jumps (`Hyd/Push.lean`), where the function is known. The checker
justifies it. New names have the number of the round (`Mem.round`). `Mem.moved` says that there was something to move.
-/

open Lean Lean.Compiler.LCNF
open Middle.M4 (PB)

namespace Middle.Inline.Passes

/-- The applications of the parameters of join points move to the jumps, checked. -/
def pushRun (K : Keep) (s : Mem) (ds : Ds) : Ds × Mem :=
  let T := Hyd.Push.pushTab s.round (others K ds)
  if T.isEmpty then (ds, s) else (Hyd.acceptDs PB Hyd.fuelG (tabO K T) ds, { s with moved := true })

theorem keeps_push (K : Keep) (s : Mem) (ds : Ds) : Keeps ds (pushRun K s ds).1 := by
  unfold pushRun
  dsimp only
  split
  · exact .refl ds
  · exact keeps_accept _ _ ds

/-- **The pass `push`.** -/
def push : Pass :=
  .checked "push" "A join point that applies its parameter leaves the application to the jumps, which know the function." pushRun keeps_push
    (size := fun K s ds => Grow.of_eq (by
      unfold pushRun
      dsimp only
      split
      · rfl
      · exact accept_size _ _ _ _))

end Middle.Inline.Passes
