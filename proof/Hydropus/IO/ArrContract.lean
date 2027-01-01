import Hydropus.ArrContract
import Hydropus.IO.Run

/-!
# The conclusion for a driver, with the contracts of the primitives on arrays of words

`Output.Runs` holds without a premise on the kernels of `PureVeir.arrCalls`: the model fails at the call of one that does not meet its contract. Here the
form with the contracts, as `Output.CorrectArr` for `Output.Correct`: the model of the second case runs over the linked kernels as they are.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.Loop
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)
open Middle.Inline.Big (NumLink tableB ArrExt numRtK gateM linkedB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-- The model over the linked kernels as they are. -/
noncomputable def modelK (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt) (L : NumLink) (F fi fuel lv : Nat) :
    CallOracle :=
  RcNumR.knotP (numRtK (q.M L.rt) E2E.Tm F) E2E.Tm fi (fueled (fuel + 4) (tableLT false r.natTag r.loops (tableB r ds C))) lv

/-- `Runs` with the contract of each primitive on arrays. -/
def RunsArr {β : Type} (r : Route) (ds : Array (Decl .impure)) (C : PureVeir.Compiler.Compiled) (q : VBuilt)
    (d : CallOracle → MemoryState → Interp β) (Q : MemoryState → β → Prop) : Prop :=
  ∀ (L : NumLink), ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map PureVeir.Compiler.sym) → ∀ μ : MemoryState, Middle.Inline.FromStart (q.M L.rt) μ →
    (∃ res, d (interpretSym (q.M L.rt)) μ = .ok res ∧ Q μ res) ∨
    ∀ F fi fuel lv, ∃ op, d (modelK r ds C q L F fi fuel lv) μ = .fail op

/-- With the contracts the two models are one. -/
theorem model_eq {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hg : linkedB q = true) (L : NumLink)
    (hA : ArrExt L.ext (PureVeir.Proof.Mpn.Cnt.arrKernels.map PureVeir.Compiler.sym)) : model r ds C q L = modelK r ds C q L := by
  funext F fi fuel lv
  unfold model modelK
  rw [Middle.Inline.Big.numRtA_eq (T := E2E.Tm) (Middle.Inline.Big.arrRuns_whole (M := q.M L.rt) (Middle.Inline.Big.linkedB_arr hg) hA)]

/-- **A driver that is correct is so with the contracts.** -/
theorem Runs.arr {β : Type} {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt}
    {d : CallOracle → MemoryState → Interp β} {Q : MemoryState → β → Prop} (h : Runs r ds C q d Q) (hg : linkedB q = true) :
    RunsArr r ds C q d Q := fun L hA μ hμ => by
  have := h L μ hμ
  rwa [model_eq hg L hA] at this

/-- `Output.Runs` with the contracts, for a text that the command wrote whole. -/
theorem _root_.Hydropus.Output.Runs.arr {β : Type} {c : Config} {ds : Array (Decl .impure)} {o : Output} {d : CallOracle → MemoryState → Interp β}
    {Q : MemoryState → β → Prop} (h : o.Runs c d Q) (he : emit c ds = .ok o) (hw : o.whole = true) :
    ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ RunsArr c.route o.pure C q d Q := by
  obtain ⟨C, q, hq, ht, H⟩ := h
  obtain ⟨rfl, ⟨-, hu, -⟩ | ⟨-, -, -, hx⟩ | ⟨hu, -⟩⟩ := emit_ok he
  · rw [hw] at hu
    cases hu
  · obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok hx
    cases hq.symm.trans hq₁
    exact ⟨C, q, hq, ht, H.arr (Middle.Inline.Checks.gateT_linked hq hg)⟩
  · rw [hw] at hu
    cases hu

end Hydropus.IO
