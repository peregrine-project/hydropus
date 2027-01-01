import Hydropus
import Hydropus.ArrayLlvm
import Hydropus.CorrectTotalNum
import Hydropus.EndInstances
import Hydropus.Entry.RunLaw
import Hydropus.Entry.ShaReturns
import Hydropus.Entry.ShaLlvm
import Hydropus.IO.AlgebraCorrect
import Hydropus.IO.AlgebraTest
import Hydropus.IO.Instance
import Hydropus.LlvmReturns
import Hydropus.StrBytes
import Hydropus.StrTyped
import LBoxEntry.RouteEEval
import LcnfProof.PassBN.WfCex
import Middle.ComposeK.Iface15.EvalRunMN
import Middle.ComposeK.Iface17.ChainHL
import Middle.ComposeK.Iface18.EndCmp
import Middle.ComposeK.Iface19.EndCF
import Middle.ComposeK.Iface19.EndLit
import Middle.ComposeK.Iface19.EndRB
import Middle.ComposeK.Own.End
import Middle.ComposeK.PrimArity.End
import Middle.ComposeK.PrimBits.Value
import Middle.ComposeK.PrimP1.EndGcd
import Middle.ComposeK.PrimP1.Log2.End
import Middle.Inline.Big.ArrLink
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
* `Hydropus.compile_correct_total`, `Hydropus.compile_correct_num`: the theorem of the command for a class of programs that is checked by a
  computation, without the assumption that the program has a value; in the second the source term is equal to the number that the module
  returns (`proof/Hydropus/CorrectTotal.lean`, `CorrectTotalNum.lean`);
* `Hydropus.accepted_correct`, `accepted_returns`, `accepted_runs`, `accepted_arrays`: the conclusions of the main theorems for the module of the LLVM IR that clang gets
  (`proof/Hydropus/LlvmCorrect.lean`, `LlvmReturns.lean`, `ArrayLlvm.lean`; for the SHA-256 command `Entry/ShaLlvm.lean`);
* `Middle.Inline.Big.ArrLink`: the premise of the end theorems on linked kernels for arrays, from the contract of each kernel;
* `Middle.Inline.Hyd.LazyArgs.lazy_text`: the driver may unfold `@[macro_inline]` functions before the front, so that `||`, `if`, … do not
  evaluate what Lean does not evaluate;
* `Hydropus.IO.tree_correct_env`: the theorem for programs with input and output, for the runs of a tree in an environment, with the algebra of these
  programs (`proof/Hydropus/IO/Algebra.lean`);
* `Hydropus.IO.Instance.two_correct`: an instance of the theorem for functions. That for a program with operations, `echo_correct` in
  `proof/Hydropus/IO/InstanceKit.lean`, is built by name only;
* `Hydropus.strTerm_typed`, `Hydropus.lits_of_strTerm`: the term with which the class reads a string literal has a typed translation, and names the string whose
  bytes the code of the literal builds;
* complete programs to which the main theorems are applied. The programs `gcd` and `log2`, which use Lean's `Nat.gcd` and `Nat.log2`, are
  `Middle.Prim.Gcd.lean_veir_gcd` and `Middle.Prim.Log2.lean_veir_log2`; those of `Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight` are
  `Middle.Prim.Bits.lean_veir_land`, `lean_veir_lor`, `lean_veir_xor` and `lean_veir_shiftRight`. Their environments are checked by evaluation in the
  kernel, which takes most of the time of a full build.
-/
