import Middle.LBoxNat.Preserve
import Pipeline.Spec.Wf

/-!
# The computed checks of a λ□ program give `WfLB`

`WfLB` (`Pipeline/Spec/Wf.lean`) is the well-formedness of a λ□ program, a conjunction of
propositions. Two Boolean functions compute it: `frontCheckS` (`Middle/LBoxNat/Preserve.lean`), on the
output of the front, and `natChecks`, before pass B. `wfLB_of_checks` (`Pipeline/Spec/Wf.lean`): if
both return `true`, the program satisfies `WfLB`. This module only collects these results.
-/
