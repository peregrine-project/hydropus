import Middle.RouteRR.RcM.Ext

/-!
# Creating a block keeps what was there

`ext_createBlock`: what `WfRewriter.createBlock` at the end of a region gives. VeIR has get/set lemmas for its three
steps (`allocEmpty`, `initBlockArguments`, `insertBlock`) and none for the whole.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

variable {c c' : WfIRContext OpCode}

theorem props_linkBetween {x : IRContext OpCode} {b : BlockPtr} {p n : Option BlockPtr} {h1 h2 h3}
    (o : OperationPtr) (k : OpCode) :
    o.getProperties! (b.linkBetween x p n h1 h2 h3) k = o.getProperties! x k := by
  unfold BlockPtr.linkBetween
  grind

theorem props_linkBetweenWithParent {x y : IRContext OpCode} {b : BlockPtr} {p n : Option BlockPtr}
    {r : RegionPtr} {h1 h2 h3 h4} (h : b.linkBetweenWithParent x p n r h1 h2 h3 h4 = some y)
    (o : OperationPtr) (k : OpCode) : o.getProperties! y k = o.getProperties! x k := by
  rw [← props_linkBetween (b := b) (p := p) (n := n) (h1 := h1) (h2 := h2) (h3 := h3) o k]
  simp only [BlockPtr.linkBetweenWithParent] at h
  split at h
  · cases h
  · rename_i z hz
    simp only [BlockPtr.setParentWithCheck] at hz
    grind

/-- VeIR has no lemma on the properties for the last step of `createBlock`. -/
theorem props_insertBlock {x y : IRContext OpCode} {b : BlockPtr} {ip : BlockInsertPoint} {h1 h2 h3}
    (h : Rewriter.insertBlock x b ip h1 h2 h3 = some y) (o : OperationPtr) (k : OpCode) :
    o.getProperties! y k = o.getProperties! x k := by
  unfold Rewriter.insertBlock at h
  split at h
  · cases h
  · exact props_linkBetweenWithParent h o k

/-- What a successful `createBlock` at the end of the region `rg` gives. -/
structure NewBlock (c : WfIRContext OpCode) (rg : RegionPtr) (ts : List MTy) (c' : WfIRContext OpCode)
    (β : BlockPtr) : Prop where
  ext : Ext c c'
  inb : β.InBounds c'.raw
  fresh : ¬ β.InBounds c.raw
  nargs : β.getNumArguments! c'.raw = ts.length
  argIn : ∀ i, i < ts.length → (ValuePtr.blockArgument (β.getArgument i)).InBounds c'.raw
  argTy : ∀ i t, ts[i]? = some t → (ValuePtr.blockArgument (β.getArgument i)).getType! c'.raw = Tm t
  noOp : β.getLastOp! c'.raw = none
  first : rg.getFirstBlock! c.raw = none → rg.getFirstBlock! c'.raw = some β
  other : ∀ β' : BlockPtr, β'.InBounds c.raw → β'.getLastOp! c'.raw = β'.getLastOp! c.raw

theorem ext_createBlock {rg : RegionPtr} {ts : List MTy} {β : BlockPtr} {hip}
    (h : WfRewriter.createBlock c (ts.map Tm).toArray (some (.atEnd rg)) hip = some (c', β)) :
    NewBlock c rg ts c' β := by
  obtain ⟨x, wf⟩ := c
  obtain ⟨y, wf'⟩ := c'
  simp only [WfRewriter.createBlock] at h
  split at h
  · cases h
  · rename_i y0 b0 hc
    obtain ⟨rfl, rfl⟩ : y0 = y ∧ b0 = β := by simpa using h
    have hin := fun p => Rewriter.createBlock_inBounds p hc
    simp only [Rewriter.createBlock] at hc
    split at hc
    · cases hc
    · rename_i x1 b1 ha
      simp only [Option.bind_eq_bind, Option.bind] at hc
      split at hc
      · cases hc
      · rename_i x2 hi
        obtain ⟨rfl, rfl⟩ : x2 = y0 ∧ b1 = b0 := by simpa using hc
        have hold : ¬ b1.InBounds x := BlockPtr.allocEmpty_not_inBounds ha
        have hp := props_insertBlock hi
        have hrg : rg.InBounds x := by simpa [Option.maybe, BlockInsertPoint.InBounds] using hip
        refine ⟨⟨fun {p} hp => ⟨?_, ?_, fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩, fun hb => ?_,
          fun _ => ?_, fun {b} hb p hp => ?_, fun hv => ?_, fun {v} hv => ?_, fun hr => ?_, fun hr b hb => ?_⟩,
          ?_, hold, ?_, fun i hi => ?_, fun i t hi => ?_, ?_, fun hr => ?_, fun β' hb => ?_⟩
        all_goals clear hin
        all_goals first
          | grind
          | (show p.getSuccessors! x2 = p.getSuccessors! x
             rw [OperationPtr.getSuccessors!_insertBlock hi, OperationPtr.getSuccessors!_initBlockArguments]
             grind [OperationPtr.getSuccessors!_def, OperationPtr.getSuccessor!_def])
          | (show p.getRegion! x2 0 = p.getRegion! x 0
             rw [OperationPtr.getRegion!_insertBlock hi, OperationPtr.getRegion!_initBlockArguments]
             exact OperationPtr.getRegion!_BlockPtr_allocEmpty ha)
          | (obtain ⟨arr, harr⟩ := wf.blockChain _ hr
             have h1 := harr.first
             have h2 := harr.last
             show _ = _
             grind)
          | (obtain ⟨arr, harr⟩ := wf.blockChain _ hrg
             have h1 := harr.first
             have h2 := harr.last
             show _ = _
             grind)

end Middle.RouteRR.RcM
