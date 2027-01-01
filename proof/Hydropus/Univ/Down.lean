/-!
# `down .zero`: the smallest program with a recursion

`down` calls itself on the predecessor. The modules `Down…` prove that `down .zero` is 0 and that its compiled module returns 0 (`DownEnd.lean`). They are
written by the command `#prog_modules` (`ProgPrint.lean`).
-/

namespace Hydropus.Univ.Down

/-- A recursion that the compiler keeps. -/
def down : Nat → Nat
  | 0 => 0
  | n + 1 => down n

/-- The program. -/
def downZero : Nat := down .zero

end Hydropus.Univ.Down
