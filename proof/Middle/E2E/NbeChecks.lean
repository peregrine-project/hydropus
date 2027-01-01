import Middle.E2E.NbeRuns.FrontAll
import Middle.E2E.NbeRuns.FrontEnd
import Middle.E2E.NbeRuns.FrontCB
import Middle.E2E.NbeRuns.ClassAll
import Middle.E2E.NbeSel

/-!
# The compiled module computes the checker

The kernel has evaluated the checks of the front and of the class, in parts (`NbeRuns/`). Two premises remain: `outFoldB`, which is a statement on compiled code
(the compiler gives a module for the source, and its sizes agree with the driver), and the cardinals of the model. Each module of `NbeRuns/` takes at most about a
minute on a quiet machine. `EraseOut`, one run of the eraser, needs more than 8 GB: the traversal has no lemma that would cut it.
-/

set_option autoImplicit false

namespace KleeneReal.Nbe

/-- **The compiled module computes the checker**, from the run of the compiler and the tower of cardinals. -/
theorem checker_runs {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ho : Hydropus.IO.Fold.outFoldB nfU.src = true) :
    Hydropus.IO.Fold.FoldRuns (Hydropus.IO.Fold.outOf nfU.src) checker := checker_compiled hm hi front_at front_end front_checks class_at ho

/-- info: 'KleeneReal.Nbe.checker_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checker_runs

end KleeneReal.Nbe
