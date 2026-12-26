import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst
import Pipeline.NonVacuity
import Middle.M4.WfCex
import Middle.Glob.Example
import Middle.Glob.Wf
import Middle.Uncurry.WfDead
import Middle.Uncurry.Wf
import Pipeline.Spec.Compose

/-!
# The intermediate programs of the λpure passes P1–P5

For a λpure program `ds`, `d1 ds`, …, `d4 ds` are the programs after P1 (known-function calls), P2
(uncurrying), P3 (uncurrying with fixpoint specialization) and P4 (dead-let elimination). The
conditions under which the passes keep the invariant `WfPure` are stated on these programs.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.M4

open Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

/-- The intermediate programs of the λpure passes. -/
def d1 (ds : Array (Decl .impure)) : Array (Decl .impure) := Middle.Known.knownDs ds
def d2 (ds : Array (Decl .impure)) : Array (Decl .impure) := Uncurry.uncurryDsP PB false (d1 ds)
def d3 (ds : Array (Decl .impure)) : Array (Decl .impure) := Uncurry.uncurryDsP PB true (d2 ds)
def d4 (ds : Array (Decl .impure)) : Array (Decl .impure) := Middle.Dead.deadDs (d3 ds)

/-- **The precondition of the composite**: `WfPure` of the source and the conditions of each
pass on its input (decidable apart from `WfPure`). -/
def PureChainPre (ds : Array (Decl .impure)) : Prop :=
  Pipeline.Spec.WfPure ds ∧ noSelfCallDs ds = true ∧ noStoreDs ds = true ∧
  noBadCallDs (d1 ds) = true ∧ noStoreDs (d1 ds) = true ∧
  Uncurry.stabOfP PB true (d2 ds) = List.nil ∧ noBadCallDs (d2 ds) = true ∧
    noStoreDs (d2 ds) = true ∧
  deadOKDs (d3 ds) = true ∧ noStoreDs (d3 ds) = true ∧
  constObjDs (d4 ds) = true ∧ arityGDs (d4 ds) = true ∧ noIncDs (d4 ds) = true ∧
    noStoreDs (d4 ds) = true

/-- **P1–P5 keep `WfPure`** under the chain precondition. -/
theorem pureM4_wf {ds : Array (Decl .impure)} (h : PureChainPre ds) :
    Pipeline.Spec.WfPure (m4Ds ds) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have w1 := P1_corrected ds h0 h1 h2
  have w2 := P2_corrected _ w1 h3 h4
  have w3 := P3_of_noSpec _ w2 h5 h6 h7
  have w4 := P4_corrected _ w3 h8 h9
  exact P5_corrected _ w4 h10 h11 h12 h13

/-- **P1–P5 as a pass with invariants** (`pre = PureChainPre`, `post = WfPure`). -/
def pureM4I : PassI PureNL PureNL :=
  pureM4.withInv PureChainPre Pipeline.Spec.WfPure (fun ds _ => pureM4_check ds) (by
    intro ds q hp hq
    have e := (pureM4_compile ds).symm.trans hq
    cases e
    exact pureM4_wf hp)

/-- **P1–P5 on `PureN`** (the language of `Pipeline.Spec`): `Pipeline.Spec.purePass` with the
chain precondition instead of the hypothesis `P_statement`. -/
def purePassC : PassI Pipeline.Spec.PureN Pipeline.Spec.PureN where
  Err := Empty
  compile := Pipeline.Spec.pureCompile
  pre := PureChainPre
  post := Pipeline.Spec.WfPure
  Rel _ n m := m = n
  wf := by
    intro ds ds' hp hq
    cases hq
    exact pureM4_wf hp
  correct := by
    intro ds ds' n _ hq hv
    cases hq
    obtain ⟨w, hw, hR⟩ := pureM4.correct (pureM4_check ds) (pureM4_compile ds)
      (show PureNL.Eval ds (.num n) from hv)
    have e := (pureM4_rel hR).num
    subst e
    exact ⟨n, hw, rfl⟩

end Middle.M4
