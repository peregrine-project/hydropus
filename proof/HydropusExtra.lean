import Hydropus
import LBoxEntry.RouteEEval
import LcnfProof.PassBN.WfCex
import Middle.ComposeK.Iface15.EvalRunMN
import Middle.ComposeK.Iface17.ChainHL
import Middle.Inline.Hyd.LazyFront
import Pipeline.Spec.WfChecks

/-!
# Hydropus: further results

Results that the main theorems (`proof/Hydropus.lean`) do not use:

* `LBoxEntry.lbox_veir_correct_eeval`: the route from λ□ for MetaRocq's full evaluation;
* `Pipeline.Spec.wfLB_of_checks`: two computed checks give the well-formedness of a λ□ program;
* `LcnfProof.PassB.N.WfB.B_wf_counterexample`, `B_wf_corrected_counterexample`,
  `B_wf_corrected2_counterexample`: programs that show why pass B needs its conditions;
* `Middle.ComposeK.Iface15.leanMN_eval_of_run`: the source value of a program by a run of the kernel;
* `Middle.ComposeK.Iface17.leanVeirValue_ofHL`: the compiler theorem with a value for programs with
  large literals;
* `Middle.Inline.Hyd.LazyArgs.lazy_text`: the driver may unfold `@[macro_inline]` functions before the front, so that `||`, `if`, … do not
  evaluate what Lean does not evaluate.
-/
