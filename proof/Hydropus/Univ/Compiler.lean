import Hydropus.Correct
import Hydropus.Univ.TowerTransport
import MetaleanExt.StructSemantics.SetUniverse

/-!
# The theorem of the front `.compiler` without the axiom on inaccessible cardinals

`Hydropus.compile_correct_compiler` uses `Cardinal.exists_inaccessibles`: the adequacy of the eraser (`computes_of_frontCompile`) takes the
set model `LM.SetInst.metaleanModel`. The copy `SetUniverses.Tw.Hydropus.compile_correct_compiler` has the sequence of cardinals as an
argument; here it is stated with a chain of universes of sets.

The chain is in `ZFSet.{0}`, since the proof of `computes_of_frontCompile` takes the model there.
-/

set_option autoImplicit false

tower_transport Hydropus.compile_correct_compiler

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst Middle.FrontProg.Closed
open Middle.ComposeK.Iface15 Middle.Inline.Hyd
open Middle.HeadlineL NaturalModel.AdeqUni.Eval

namespace Hydropus.Univ

/-- **`Hydropus.compile_correct_compiler` with a chain of universes of sets as a premise**, and without the axiom on inaccessible cardinals. -/
theorem compile_correct_compiler (hU : SetUniverses.InfiniteChain.{0}) {c : Config} {p : Compiled c} {P : LcnfProgram} (hP : p.lcnf = .ok P)
    (r : P.run.Hyps) {o : Output} (ho : p.out.get = .ok o) :
    ∀ v n, SrcEval (evalEnvOf P.x.s.view P.x.s.cfg P.x.s.P) (SrcConv r.1.a.1.E r.1.a.1.B List.nil) P.x.s.e v → IsNatVal v n →
      LcnfGen.NumOf r.1.a.1 r.1.a.1.t n ∧ o.Correct c n :=
  hU.elim fun κ hm hi => SetUniverses.Tw.Hydropus.compile_correct_compiler κ hm hi hP r ho

end Hydropus.Univ
