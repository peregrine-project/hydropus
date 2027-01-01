import Middle.RouteRR.RcM.Module

/-!
# When VeIR's creation steps succeed

VeIR's `createOp`, `createBlock` and `createRegion` give `none` if the next number of the context is taken, or if a region already has a parent.

* `Below c`: the numbers of the operations, blocks and regions of `c` are below its next number. The steps keep this (`below_region`, `below_block`,
  `below_op`); VeIR has no lemma on the next number.
* `region_some`, `block_some`, `emit_some`: with `Below`, the steps succeed.
* `below_create`: the context that the builder starts from has this property.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-- The numbers that are in use are below the next one. -/
structure Below (c : IRContext OpCode) : Prop where
  op : ∀ o : OperationPtr, o.InBounds c → o.id < c.nextID
  blk : ∀ β : BlockPtr, β.InBounds c → β.id < c.nextID
  reg : ∀ r : RegionPtr, r.InBounds c → r.id < c.nextID

variable {c c' : IRContext OpCode}

/-! ## The next number -/

theorem next_pushBlockArgument {β : BlockPtr} {t : TypeAttr} {h1} : (Rewriter.pushBlockArgument c β t h1).nextID = c.nextID := by
  unfold Rewriter.pushBlockArgument; rfl

theorem next_initBlockArguments {β : BlockPtr} {ts : Array TypeAttr} {i : Nat} {h1 h2} :
    (Rewriter.initBlockArguments c β ts i h1 h2).nextID = c.nextID := by
  fun_induction Rewriter.initBlockArguments with
  | case1 => rfl
  | case2 => rename_i ih; exact ih.trans next_pushBlockArgument

theorem next_initOpResults {o : OperationPtr} {ts : Array TypeAttr} {i : Nat} {h1 h2} :
    (Rewriter.initOpResults c o ts i h1 h2).nextID = c.nextID := by
  fun_induction Rewriter.initOpResults with
  | case1 => rfl
  | case2 => rename_i ih; rw [ih]; rfl

theorem next_blockBetween {b : BlockPtr} {p n : Option BlockPtr} {h1 h2 h3} : (b.linkBetween c p n h1 h2 h3).nextID = c.nextID := by
  unfold BlockPtr.linkBetween
  cases p <;> cases n <;> rfl

theorem next_opBetween {o : OperationPtr} {p n : Option OperationPtr} {h1 h2 h3} : (o.linkBetween c p n h1 h2 h3).nextID = c.nextID := by
  unfold OperationPtr.linkBetween
  cases p <;> cases n <;> rfl

theorem next_blockLink {b : BlockPtr} {p n : Option BlockPtr} {r : RegionPtr} {h1 h2 h3 h4}
    (h : b.linkBetweenWithParent c p n r h1 h2 h3 h4 = some c') : c'.nextID = c.nextID := by
  rw [← next_blockBetween (c := c) (b := b) (p := p) (n := n) (h1 := h1) (h2 := h2) (h3 := h3)]
  unfold BlockPtr.linkBetweenWithParent at h
  dsimp only at h
  split at h
  · cases h
  · rename_i c1 hc
    have e : c1.nextID = (b.linkBetween c p n h1 h2 h3).nextID := by
      unfold BlockPtr.setParentWithCheck at hc
      split at hc
      · cases hc
      · cases hc; rfl
    cases p <;> cases n <;> (cases h; exact e)

theorem next_opLink {o : OperationPtr} {p n : Option OperationPtr} {β : BlockPtr} {h1 h2 h3 h4}
    (h : o.linkBetweenWithParent c p n β h1 h2 h3 h4 = some c') : c'.nextID = c.nextID := by
  rw [← next_opBetween (c := c) (o := o) (p := p) (n := n) (h1 := h1) (h2 := h2) (h3 := h3)]
  unfold OperationPtr.linkBetweenWithParent at h
  dsimp only at h
  split at h
  · cases h
  · rename_i c1 hc
    have e : c1.nextID = (o.linkBetween c p n h1 h2 h3).nextID := by
      unfold OperationPtr.setParentWithCheck at hc
      split at hc
      · cases hc
      · cases hc; rfl
    cases p <;> cases n <;> (cases h; exact e)

theorem next_setFirstUse {v : ValuePtr} {u : Option OpOperandPtr} {h1} : (v.setFirstUse c u h1).nextID = c.nextID := by
  cases v <;> rfl

theorem next_insertUse {u : OpOperandPtr} {h1 h2} : (u.insertIntoCurrent c h1 h2).nextID = c.nextID := by
  unfold OpOperandPtr.insertIntoCurrent
  dsimp only
  split <;> exact next_setFirstUse.trans rfl

theorem next_insertBlockUse {u : BlockOperandPtr} {h1 h2} : (u.insertIntoCurrent c h1 h2).nextID = c.nextID := by
  unfold BlockOperandPtr.insertIntoCurrent
  dsimp only
  split <;> rfl

theorem next_pushOperand {o : OperationPtr} {v : ValuePtr} {h1 h2 h3} :
    (Rewriter.pushOperand c o v h1 h2 h3).nextID = c.nextID := by
  unfold Rewriter.pushOperand
  exact next_insertUse.trans rfl

theorem next_pushBlockOperand {o : OperationPtr} {b : BlockPtr} {h1 h2 h3} :
    (Rewriter.pushBlockOperand c o b h1 h2 h3).nextID = c.nextID := by
  unfold Rewriter.pushBlockOperand
  exact next_insertBlockUse.trans rfl

theorem next_initOpOperands {o : OperationPtr} {vs : Array ValuePtr} : ∀ {n : Nat} {c : IRContext OpCode} {h1 h2 h3 h4},
    (Rewriter.initOpOperands c o h1 vs h2 h3 n h4).nextID = c.nextID
  | 0, c, _, _, _, _ => by unfold Rewriter.initOpOperands; rfl
  | n + 1, c, _, _, _, _ => by
    unfold Rewriter.initOpOperands
    exact next_initOpOperands.trans next_pushOperand

theorem next_initBlockOperands {o : OperationPtr} {vs : Array BlockPtr} : ∀ {n : Nat} {c : IRContext OpCode} {h1 h2 h3 h4},
    (Rewriter.initBlockOperands c o vs n h1 h2 h3 h4).nextID = c.nextID
  | 0, c, _, _, _, _ => by unfold Rewriter.initBlockOperands; rfl
  | n + 1, c, _, _, _, _ => by
    unfold Rewriter.initBlockOperands
    exact next_initBlockOperands.trans next_pushBlockOperand

theorem next_initOpRegions {o : OperationPtr} {rs : Array RegionPtr} {i : Nat} {h1 h2 h3 h4}
    (h : Rewriter.initOpRegions c o rs i h1 h2 h3 h4 = some c') : c'.nextID = c.nextID := by
  fun_induction Rewriter.initOpRegions with
  | case1 => cases h; rfl
  | case2 => rename_i ih; rw [ih h]; rfl
  | case3 => cases h

/-! ## The steps keep `Below` -/

variable {Dialect : Type} [HasOpInfo Dialect] [HasDialect OpCode Dialect]

theorem alloc_op {code : Dialect} {pr : propertiesOf code} {o : OperationPtr} (h : Rewriter.createEmptyOp c code pr = some (c', o)) :
    o.id = c.nextID ∧ c'.nextID = c.nextID + 1 := by
  unfold Rewriter.createEmptyOp OperationPtr.allocEmpty at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem next_createOp {code : Dialect} {ts vs bs rs} {pr : propertiesOf code} {ip : Option InsertPoint} {h1 h2 h3 h4 h5} {o : OperationPtr}
    (h : Rewriter.createOp c code ts vs bs rs pr ip h1 h2 h3 h4 h5 = some (c', o)) : o.id = c.nextID ∧ c'.nextID = c.nextID + 1 := by
  simp only [Rewriter.createOp] at h
  split at h
  · cases h
  · rename_i c1 o1 h1
    obtain ⟨e1, e2⟩ := alloc_op h1
    split at h
    · cases h
    · rename_i c2 h2
      have e3 := (next_initOpRegions h2).trans next_initOpResults
      split at h
      · split at h
        · cases h
        · rename_i c3 h3
          cases h
          refine ⟨e1, ?_⟩
          simp only [Rewriter.insertOp] at h3
          split at h3
          · cases h3
          · rw [next_opLink h3, next_initBlockOperands, next_initOpOperands, e3, e2]
      · cases h
        exact ⟨e1, by rw [next_initBlockOperands, next_initOpOperands, e3, e2]⟩

theorem below_op {code : Dialect} {ts vs bs rs} {pr : propertiesOf code} {ip : Option InsertPoint} {h1 h2 h3 h4 h5} {o : OperationPtr}
    (hb : Below c) (h : Rewriter.createOp c code ts vs bs rs pr ip h1 h2 h3 h4 h5 = some (c', o)) : Below c' := by
  obtain ⟨e1, e2⟩ := next_createOp h
  have k := fun p => Rewriter.createOp_inBounds p h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := k (.operation p)
    have := hb.op p
    grind
  · have := k (.block p)
    have := hb.blk p
    grind
  · have := k (.region p)
    have := hb.reg p
    grind

theorem next_createBlock {ts} {ip : Option BlockInsertPoint} {h1 h2} {β : BlockPtr}
    (h : Rewriter.createBlock c ts ip h1 h2 = some (c', β)) : β.id = c.nextID ∧ c'.nextID = c.nextID + 1 := by
  simp only [Rewriter.createBlock] at h
  split at h
  · cases h
  · rename_i c1 b1 ha
    have e : b1.id = c.nextID ∧ c1.nextID = c.nextID + 1 := by
      unfold BlockPtr.allocEmpty at ha
      dsimp only at ha
      split at ha
      · cases ha
      · cases ha; exact ⟨rfl, rfl⟩
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨c2, h2, rfl, rfl⟩ := h
      refine ⟨e.1, ?_⟩
      simp only [Rewriter.insertBlock] at h2
      split at h2
      · cases h2
      · rw [next_blockLink h2, next_initBlockArguments, e.2]
    · cases h
      exact ⟨e.1, next_initBlockArguments.trans e.2⟩

theorem below_block {ts} {ip : Option BlockInsertPoint} {h1 h2} {β : BlockPtr} (hb : Below c)
    (h : Rewriter.createBlock c ts ip h1 h2 = some (c', β)) : Below c' := by
  obtain ⟨e1, e2⟩ := next_createBlock h
  have k := fun p => Rewriter.createBlock_inBounds p h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := k (.operation p)
    have := hb.op p
    grind
  · have := k (.block p)
    have := hb.blk p
    grind
  · have := k (.region p)
    have := hb.reg p
    grind

theorem next_region {r : RegionPtr} (h : Rewriter.createRegion c = some (c', r)) : r.id = c.nextID ∧ c'.nextID = c.nextID + 1 := by
  unfold Rewriter.createRegion RegionPtr.allocEmpty at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem below_region {r : RegionPtr} (hb : Below c) (h : Rewriter.createRegion c = some (c', r)) : Below c' := by
  obtain ⟨e1, e2⟩ := next_region h
  have k := fun p => Rewriter.createRegion_genericPtr_mono p h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := k (.operation p)
    have := hb.op p
    grind
  · have := k (.block p)
    have := hb.blk p
    grind
  · have := k (.region p)
    have := hb.reg p
    grind

/-! ## The steps succeed -/

theorem region_some (hb : Below c) : ∃ c' r, Rewriter.createRegion c = some (c', r) := by
  unfold Rewriter.createRegion RegionPtr.allocEmpty
  dsimp only
  split
  · rename_i h
    exact absurd (hb.reg ⟨c.nextID⟩ (Std.HashMap.mem_iff_contains.2 h)) (Nat.lt_irrefl _)
  · exact ⟨_, _, rfl⟩

/-- Linking an operation fails only if it has a parent. -/
theorem opLink_ne {o : OperationPtr} {p n : Option OperationPtr} {β : BlockPtr} {h1 h2 h3 h4}
    (hn : o.linkBetweenWithParent c p n β h1 h2 h3 h4 = none) : o.getParent! c ≠ none := by
  intro hp
  unfold OperationPtr.linkBetweenWithParent at hn
  dsimp only at hn
  split at hn
  · rename_i h
    unfold OperationPtr.setParentWithCheck at h
    split at h
    · grind
    · cases h
  · cases p <;> cases n <;> cases hn

/-- Linking a block fails only if it has a parent. -/
theorem blockLink_ne {b : BlockPtr} {p n : Option BlockPtr} {r : RegionPtr} {h1 h2 h3 h4}
    (hn : b.linkBetweenWithParent c p n r h1 h2 h3 h4 = none) : b.getParent! c ≠ none := by
  intro hp
  unfold BlockPtr.linkBetweenWithParent at hn
  dsimp only at hn
  split at hn
  · rename_i h
    unfold BlockPtr.setParentWithCheck at h
    split at h
    · grind
    · cases h
  · cases p <;> cases n <;> cases hn

theorem block_some {ts} {rg : RegionPtr} {h1 h2} (hb : Below c) :
    ∃ c' β, Rewriter.createBlock c ts (some (.atEnd rg)) h1 h2 = some (c', β) := by
  cases h : Rewriter.createBlock c ts (some (.atEnd rg)) h1 h2 with
  | some q => exact ⟨q.1, q.2, rfl⟩
  | none =>
    exfalso
    simp only [Rewriter.createBlock] at h
    split at h
    · rename_i ha
      unfold BlockPtr.allocEmpty at ha
      dsimp only at ha
      split at ha
      · rename_i hc
        exact absurd (hb.blk ⟨c.nextID⟩ (Std.HashMap.mem_iff_contains.2 hc)) (Nat.lt_irrefl _)
      · cases ha
    · rename_i c1 b1 ha
      simp only [Option.bind_eq_bind, Option.bind_eq_none_iff, reduceCtorEq, imp_false] at h
      have hp : b1.getParent! c1 = none := by grind
      simp only [Rewriter.insertBlock, BlockInsertPoint.region] at h
      exact blockLink_ne (Option.eq_none_iff_forall_ne_some.2 h) (BlockPtr.getParent!_initBlockArguments.trans hp)

theorem initOpRegions_some {o : OperationPtr} {rs : Array RegionPtr} {i : Nat} {h1 h2 h3 h4} (hs : rs.size ≤ i + 1)
    (hp : ∀ r ∈ rs, r.getParent! c = none) : ∃ c', Rewriter.initOpRegions c o rs i h1 h2 h3 h4 = some c' := by
  unfold Rewriter.initOpRegions
  split
  · exact ⟨_, rfl⟩
  · rename_i hi
    dsimp only
    split
    · unfold Rewriter.initOpRegions
      split
      · exact ⟨_, rfl⟩
      · omega
    · rename_i hn
      exact absurd (hp _ (Array.getElem_mem _)) hn

theorem op_some {code : Dialect} {ts vs bs rs} {pr : propertiesOf code} {β : BlockPtr} {h1 h2 h3 h4 h5} (hb : Below c) (hs : rs.size ≤ 1)
    (hp : ∀ r ∈ rs, r.getParent! c = none) :
    ∃ c' o, Rewriter.createOp c code ts vs bs rs pr (some (.atEnd β)) h1 h2 h3 h4 h5 = some (c', o) := by
  cases h : Rewriter.createOp c code ts vs bs rs pr (some (.atEnd β)) h1 h2 h3 h4 h5 with
  | some q => exact ⟨q.1, q.2, rfl⟩
  | none =>
    exfalso
    simp only [Rewriter.createOp] at h
    split at h
    · rename_i ha
      unfold Rewriter.createEmptyOp OperationPtr.allocEmpty at ha
      dsimp only at ha
      split at ha
      · rename_i hc
        exact absurd (hb.op ⟨c.nextID⟩ (Std.HashMap.mem_iff_contains.2 hc)) (Nat.lt_irrefl _)
      · cases ha
    · rename_i c1 o1 ha
      split at h
      · rename_i hr
        obtain ⟨c2, h2⟩ := initOpRegions_some (c := Rewriter.initOpResults c1 o1 ts 0 (by grind) (by grind)) (o := o1) (rs := rs)
          (h1 := by grind) (h2 := by grind) (h3 := by grind) (h4 := rfl) (by omega)
          (fun r hr => by rw [RegionPtr.getParent!_initOpResults, RegionPtr.getParent!_createEmptyOp ha]; exact hp r hr)
        rw [h2] at hr
        cases hr
      · rename_i c2 hr
        have hpo : o1.getParent! c2 = none := by
          rw [OperationPtr.getParent!_initOpRegions hr, OperationPtr.getParent!_initOpResults, OperationPtr.getParent!_createEmptyOp ha]
          simp
        split at h
        · rename_i hi
          simp only [Rewriter.insertOp, InsertPoint.block] at hi
          exact opLink_ne hi (OperationPtr.getParent!_initBlockOperands.trans (OperationPtr.getParent!_initOpOperands.trans hpo))
        · cases h

/-! ## The same for the builder's steps, on well-formed contexts -/

theorem wf_region_some {c : WfIRContext OpCode} (hb : Below c.raw) :
    ∃ c' r, WfRewriter.createRegion c = some (c', r) ∧ Below c'.raw ∧ r.getParent! c'.raw = none := by
  obtain ⟨x, r, h⟩ := region_some hb
  have hp : r.getParent! x = none := by rw [RegionPtr.getParent!_createRegion h]; simp
  unfold WfRewriter.createRegion
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i x' r' h'
    rw [h] at h'; cases h'
    exact ⟨_, _, rfl, below_region hb h, hp⟩

theorem wf_block_some {c : WfIRContext OpCode} (hb : Below c.raw) (ts : Array TypeAttr) (rg : RegionPtr) (hip) :
    ∃ c' β, WfRewriter.createBlock c ts (some (.atEnd rg)) hip = some (c', β) ∧ Below c'.raw ∧
      ∀ r : RegionPtr, r.getParent! c'.raw = r.getParent! c.raw := by
  obtain ⟨x, β, h⟩ := block_some (ts := ts) (rg := rg) (h1 := c.wellFormed.inBounds) (h2 := hip) hb
  have hp : ∀ r : RegionPtr, r.getParent! x = r.getParent! c.raw := fun r => by
    have h' := h
    simp only [Rewriter.createBlock] at h'
    split at h'
    · cases h'
    · rename_i c1 b1 ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨c2, h2, rfl, rfl⟩ := h'
      rw [RegionPtr.getParent!_insertBlock h2, RegionPtr.getParent!_initBlockArguments, RegionPtr.getParent!_BlockPtr_allocEmpty ha]
  unfold WfRewriter.createBlock
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i x' r' h'
    rw [h] at h'; cases h'
    exact ⟨_, _, rfl, below_block hb h, hp⟩

/-- **`emit` succeeds** with operands, targets and regions of the context; a region must have no parent. -/
theorem emit_some {c : WfIRContext OpCode} {β : BlockPtr} {d : OpD} {rs : List RegionPtr} (hb : Below c.raw) (h1 : ∀ v ∈ d.args, v.InBounds c.raw)
    (h2 : ∀ b ∈ d.succs, b.InBounds c.raw) (h3 : ∀ r ∈ rs, r.InBounds c.raw) (h4 : β.InBounds c.raw) (hs : rs.length ≤ 1)
    (hp : ∀ r ∈ rs, r.getParent! c.raw = none) :
    ∃ c' o, emit c β d rs = some (c', o) ∧ Below c'.raw ∧ ∀ r : RegionPtr, r ∉ rs → r.getParent! c'.raw = r.getParent! c.raw := by
  have h1' : ∀ v, v ∈ d.args.toArray → v.InBounds c.raw := by simpa using h1
  have h2' : ∀ b, b ∈ d.succs.toArray → b.InBounds c.raw := by simpa using h2
  have h3' : ∀ r, r ∈ rs.toArray → r.InBounds c.raw := by simpa using h3
  have key : ∃ c' o, emit c β d rs = some (c', o) ∧ Below c'.raw := by
    unfold Middle.RouteRR.RcM.emit
    rw [dite_eq_left h1', dite_eq_left h2', dite_eq_left h3', dite_eq_left h4]
    obtain ⟨x, o, h⟩ := op_some (code := OpCode.llvm d.code) (ts := (d.res.toList.map fun q => Tm q.2).toArray) (vs := d.args.toArray) (bs := d.succs.toArray)
      (rs := rs.toArray) (pr := d.props) (β := β) (h1 := h1') (h2 := h2') (h3 := h3') (h4 := by simpa [Option.maybe] using h4)
      (h5 := c.wellFormed.inBounds) hb (by simpa using hs) (by simpa using hp)
    unfold WfRewriter.createOp
    split
    · rename_i h'; rw [h] at h'; cases h'
    · rename_i x' r' h'
      rw [h] at h'; cases h'
      exact ⟨_, _, rfl, below_op hb h⟩
  obtain ⟨c', o, h, hb'⟩ := key
  refine ⟨c', o, h, hb', fun r hr => ?_⟩
  unfold Middle.RouteRR.RcM.emit at h
  rw [dite_eq_left h1', dite_eq_left h2', dite_eq_left h3', dite_eq_left h4] at h
  rw [RegionPtr.getParent!_WfRewriter_createOp h]
  simp [hr]

/-! ## The start of the builder -/

theorem below_empty : Below (IRContext.empty OpCode) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
    simp [IRContext.empty, OperationPtr.InBounds, BlockPtr.InBounds, RegionPtr.InBounds] at hp

theorem below_create {c : WfIRContext OpCode} {mop : OperationPtr} (h : WfIRContext.create OpCode = some (c, mop)) : Below c.raw := by
  unfold WfIRContext.create at h
  split at h
  · cases h
  · rename_i x op hx
    have hb : Below x := by
      unfold IRContext.create at hx
      split at hx
      · cases hx
      · rename_i h1
        split at hx
        · cases hx
        · rename_i h2
          split at hx
          · cases hx
          · rename_i h3
            cases hx
            exact below_block (below_op (below_region below_empty h1) h2) h3
    cases h
    exact ⟨hb.op, hb.blk, hb.reg⟩

end Middle.Inline.Checks
