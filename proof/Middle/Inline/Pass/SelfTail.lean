import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Accept

/-!
# The pass `selftail`

A function with a self tail call returns through a join point (`Hyd.Opt.throughJp`). The emitter with counts makes a jump of a direct self tail call only without a change of a
count behind it, and its proof excludes that form; through the join point the emitter leaves the call, and the pass on the finished function makes the jump. The checker justifies
the step. A call that `sink` has moved can be a self tail call now, so the pass comes again after `sink`.
-/

open Middle.M4 (PB)

namespace Middle.Inline.Passes

/-- The step for self tail calls, for the functions outside of `K`. -/
def selftailRun (K : Keep) (ds : Ds) : Ds :=
  let T := Hyd.Fast.tailTab (others K ds)
  Hyd.acceptDs PB Hyd.fuelG (tabO K T) ds

theorem selftailRun_empty (ds : Ds) : selftailRun {} ds = Hyd.tailStep ds := by
  simp only [selftailRun, tabO_empty, others_empty]; rfl

/-- **The pass `selftail`.** -/
def selftail : Pass :=
  .pure "selftail" "A function that ends with a call of itself returns through a join point, so that the call becomes a jump." selftailRun
    (fun _ ds => keeps_accept _ _ ds) (size := fun _ _ => Grow.of_eq (accept_size _ _ _ _))

end Middle.Inline.Passes
