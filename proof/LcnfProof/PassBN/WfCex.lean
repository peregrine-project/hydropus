import LcnfProof.PassBN.WfBC3

/-!
# Why pass B needs the conditions of `WfLBE3`

Pass B maps a program that satisfies `WfLBE3` to a program that satisfies `WfPure`, the precondition
of the emitter (`Callee.B_wf_corrected3`). `WfLBE3` is `WfLB` with four computed conditions. Three
of them are necessary in the following sense: for each there is a program that satisfies the
conditions before it, that pass B compiles, and whose output does not satisfy `WfPure`.

* `B_wf_counterexample` (for `opsB`, in `WfB.lean`): `Nat.pred 6`. The output calls `Nat.pred`, an
  operation that the runtime specification does not contain, so `wcheck` is false.
* `B_wf_corrected_counterexample` (for `fmtB`, in `WfBC2.lean`): a constructor with 256 fields,
  applied to 256 literals. The emitter's fragment has constructor objects with fewer than 256 fields.
* `B_wf_corrected2_counterexample` (for `selfB`, in `WfBC3.lean`): `c := let x := c in c`. The output
  has a self tail call, which the emitter compiles as a loop, and a second call of the same function.

The three programs are evaluated by the kernel. This module only collects the three results.
-/
