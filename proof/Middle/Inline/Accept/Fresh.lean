import Middle.RouteRR.RcM.Ext
import Middle.RouteRR.RcM.ExtBlock

/-!
# VeIR's rewriter does not refuse a new operation, block or region

`createOp`, `createBlock` and `createRegion` give none only if the next id is in use, if a region has a parent already, or if the place of insertion is not in the context.
VeIR has no lemma on `nextID`. `FreshR`: all ids in use are below `nextID`. Each step of the builder keeps it and succeeds.

* `nx_*`: no change of a field changes `nextID`.
* `createRegionR_ok`, `createBlockR_ok`, `createOpR_ok`: the steps on raw contexts succeed.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

/-- All ids in use are below the next one. -/
structure FreshR (x : IRContext OpCode) : Prop where
  op : ∀ o : OperationPtr, o.InBounds x → o.id < x.nextID
  blk : ∀ b : BlockPtr, b.InBounds x → b.id < x.nextID
  reg : ∀ r : RegionPtr, r.InBounds x → r.id < x.nextID

variable {x y : IRContext OpCode}

/-! ## No change of a field changes `nextID` -/

theorem nx_pushResult {o : OperationPtr} {t h} : (Rewriter.pushResult x o t h).nextID = x.nextID := rfl

theorem nx_pushArg {b : BlockPtr} {t h} : (Rewriter.pushBlockArgument x b t h).nextID = x.nextID := by
  unfold Rewriter.pushBlockArgument; rfl

theorem nx_pushRegion {o : OperationPtr} {r h1 h2 h3} : (Rewriter.pushRegion x o r h1 h2 h3).nextID = x.nextID := rfl

theorem nx_firstUse {v : ValuePtr} {u h} : (v.setFirstUse x u h).nextID = x.nextID := by
  cases v <;> rfl

theorem nx_insUse {p : OpOperandPtr} {h1 h2} : (p.insertIntoCurrent x h1 h2).nextID = x.nextID := by
  unfold OpOperandPtr.insertIntoCurrent
  dsimp only
  split
  · rw [nx_firstUse]; rfl
  · show (ValuePtr.setFirstUse _ _ _ _).nextID = _
    rw [nx_firstUse]; rfl

theorem nx_insBlockUse {p : BlockOperandPtr} {h1 h2} : (p.insertIntoCurrent x h1 h2).nextID = x.nextID := by
  unfold BlockOperandPtr.insertIntoCurrent
  dsimp only
  split <;> rfl

theorem nx_pushOperand {o : OperationPtr} {v h1 h2 h3} : (Rewriter.pushOperand x o v h1 h2 h3).nextID = x.nextID := by
  unfold Rewriter.pushOperand
  dsimp only
  rw [nx_insUse]; rfl

theorem nx_pushBlockOperand {o : OperationPtr} {v h1 h2 h3} :
    (Rewriter.pushBlockOperand x o v h1 h2 h3).nextID = x.nextID := by
  unfold Rewriter.pushBlockOperand
  dsimp only
  rw [nx_insBlockUse]; rfl

theorem nx_results (o : OperationPtr) (ts : Array TypeAttr) : ∀ (n : Nat) (x : IRContext OpCode) (i : Nat) (h1 h2),
    ts.size - i = n → (Rewriter.initOpResults x o ts i h1 h2).nextID = x.nextID
  | 0, x, i, h1, h2, hn => by
    rw [Rewriter.initOpResults.eq_1, dite_eq_left (by omega)]
  | n + 1, x, i, h1, h2, hn => by
    rw [Rewriter.initOpResults.eq_1, dite_eq_right (by omega)]
    exact (nx_results o ts n _ _ _ _ (by omega)).trans nx_pushResult

theorem nx_args (b : BlockPtr) (ts : Array TypeAttr) : ∀ (n : Nat) (x : IRContext OpCode) (i : Nat) (h1 h2),
    ts.size - i = n → (Rewriter.initBlockArguments x b ts i h1 h2).nextID = x.nextID
  | 0, x, i, h1, h2, hn => by
    rw [Rewriter.initBlockArguments.eq_1, dite_eq_left (by omega)]
  | n + 1, x, i, h1, h2, hn => by
    rw [Rewriter.initBlockArguments.eq_1, dite_eq_right (by omega)]
    exact (nx_args b ts n _ _ _ _ (by omega)).trans nx_pushArg

theorem nx_operands (o : OperationPtr) (vs : Array ValuePtr) : ∀ (n : Nat) (x : IRContext OpCode) (h1 h2 h3 h4),
    (Rewriter.initOpOperands x o h1 vs h2 h3 n h4).nextID = x.nextID
  | 0, x, h1, h2, h3, h4 => by rw [Rewriter.initOpOperands.eq_1]
  | n + 1, x, h1, h2, h3, h4 => by
    rw [Rewriter.initOpOperands.eq_2]
    exact (nx_operands o vs n _ _ _ _ _).trans nx_pushOperand

theorem nx_blockOperands (o : OperationPtr) (vs : Array BlockPtr) : ∀ (n : Nat) (x : IRContext OpCode) (h1 h2 h3 h4),
    (Rewriter.initBlockOperands x o vs n h1 h2 h3 h4).nextID = x.nextID
  | 0, x, h1, h2, h3, h4 => by rw [Rewriter.initBlockOperands.eq_1]
  | n + 1, x, h1, h2, h3, h4 => by
    rw [Rewriter.initBlockOperands.eq_2]
    exact (nx_blockOperands o vs n _ _ _ _ _).trans nx_pushBlockOperand

theorem nx_linkBlock {b : BlockPtr} {p n : Option BlockPtr} {h1 h2 h3} : (b.linkBetween x p n h1 h2 h3).nextID = x.nextID := by
  unfold BlockPtr.linkBetween
  cases p <;> cases n <;> rfl

theorem nx_linkOp {b : OperationPtr} {p n : Option OperationPtr} {h1 h2 h3} :
    (b.linkBetween x p n h1 h2 h3).nextID = x.nextID := by
  unfold OperationPtr.linkBetween
  cases p <;> cases n <;> rfl

/-! ## The last step: the new object has no parent, so the insertion succeeds -/

theorem linkBlock_ok {b : BlockPtr} {p : Option BlockPtr} {rg : RegionPtr} {h1 h2 h3 h4} (hp : b.getParent! x = none) :
    ∃ y, b.linkBetweenWithParent x p none rg h1 h2 h3 h4 = some y ∧ y.nextID = x.nextID := by
  have h5 : b.getParent! (b.linkBetween x p none h1 h2 h3) = none := by grind
  simp only [BlockPtr.linkBetweenWithParent]
  split
  · rename_i he
    exfalso
    simp only [BlockPtr.setParentWithCheck] at he
    grind
  · rename_i z he
    have hz : z.nextID = x.nextID := by
      rw [← nx_linkBlock (b := b) (p := p) (n := none) (h1 := h1) (h2 := h2) (h3 := h3)]
      simp only [BlockPtr.setParentWithCheck] at he
      split at he
      · cases he
      · cases he; rfl
    cases p <;> exact ⟨_, rfl, hz⟩

theorem linkOp_ok {b : OperationPtr} {p : Option OperationPtr} {rg : BlockPtr} {h1 h2 h3 h4}
    (hp : b.getParent! x = none) :
    ∃ y, b.linkBetweenWithParent x p none rg h1 h2 h3 h4 = some y ∧ y.nextID = x.nextID := by
  have h5 : b.getParent! (b.linkBetween x p none h1 h2 h3) = none := by grind
  simp only [OperationPtr.linkBetweenWithParent]
  split
  · rename_i he
    exfalso
    simp only [OperationPtr.setParentWithCheck] at he
    grind
  · rename_i z he
    have hz : z.nextID = x.nextID := by
      rw [← nx_linkOp (b := b) (p := p) (n := none) (h1 := h1) (h2 := h2) (h3 := h3)]
      simp only [OperationPtr.setParentWithCheck] at he
      split at he
      · cases he
      · cases he; rfl
    cases p <;> exact ⟨_, rfl, hz⟩

theorem insertBlock_ok {b : BlockPtr} {rg : RegionPtr} {h1 h2 h3} (hp : b.getParent! x = none) :
    ∃ y, Rewriter.insertBlock x b (.atEnd rg) h1 h2 h3 = some y ∧ y.nextID = x.nextID := by
  unfold Rewriter.insertBlock
  exact linkBlock_ok hp

theorem insertOp_ok {o : OperationPtr} {b : BlockPtr} {h1 h2 h3} (hp : o.getParent! x = none) :
    ∃ y, Rewriter.insertOp x o (.atEnd b) h1 h2 h3 = some y ∧ y.nextID = x.nextID := by
  unfold Rewriter.insertOp
  exact linkOp_ok hp

/-! ## The three steps on raw contexts -/

theorem allocOp_ok {D : Type} [HasOpInfo D] [HasDialect OpCode D] (hf : FreshR x) (ty : D) (pr : propertiesOf ty) :
    ∃ y o, OperationPtr.allocEmpty x ty pr = some (y, o) ∧ y.nextID = x.nextID + 1 ∧ o.id = x.nextID := by
  have hn : ¬ x.operations.contains (⟨x.nextID⟩ : OperationPtr) = true := fun hc => by
    have := hf.op ⟨x.nextID⟩ (by simpa [OperationPtr.InBounds] using hc)
    exact absurd this (Nat.lt_irrefl _)
  unfold OperationPtr.allocEmpty
  dsimp only
  rw [dite_eq_right hn]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem allocBlock_ok (hf : FreshR x) :
    ∃ y o, BlockPtr.allocEmpty x = some (y, o) ∧ y.nextID = x.nextID + 1 ∧ o.id = x.nextID := by
  have hn : ¬ x.blocks.contains (⟨x.nextID⟩ : BlockPtr) = true := fun hc => by
    have := hf.blk ⟨x.nextID⟩ (by simpa [BlockPtr.InBounds] using hc)
    exact absurd this (Nat.lt_irrefl _)
  unfold BlockPtr.allocEmpty
  dsimp only
  rw [dite_eq_right hn]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem allocRegion_ok (hf : FreshR x) :
    ∃ y o, RegionPtr.allocEmpty x = some (y, o) ∧ y.nextID = x.nextID + 1 ∧ o.id = x.nextID := by
  have hn : ¬ x.regions.contains (⟨x.nextID⟩ : RegionPtr) = true := fun hc => by
    have := hf.reg ⟨x.nextID⟩ (by simpa [RegionPtr.InBounds] using hc)
    exact absurd this (Nat.lt_irrefl _)
  unfold RegionPtr.allocEmpty
  dsimp only
  rw [dite_eq_right hn]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- One new object with the id `nextID`. -/
theorem FreshR.step (h : FreshR x) (hn : y.nextID = x.nextID + 1)
    (ho : ∀ o : OperationPtr, o.InBounds y → o.InBounds x ∨ o.id = x.nextID)
    (hb : ∀ b : BlockPtr, b.InBounds y → b.InBounds x ∨ b.id = x.nextID)
    (hr : ∀ r : RegionPtr, r.InBounds y → r.InBounds x ∨ r.id = x.nextID) : FreshR y := by
  refine ⟨fun o h' => ?_, fun b h' => ?_, fun r h' => ?_⟩
  · rcases ho o h' with h1 | h1
    · have := h.op o h1; omega
    · omega
  · rcases hb b h' with h1 | h1
    · have := h.blk b h1; omega
    · omega
  · rcases hr r h' with h1 | h1
    · have := h.reg r h1; omega
    · omega

theorem createRegionR_ok (hf : FreshR x) : ∃ y r, Rewriter.createRegion x = some (y, r) ∧ FreshR y := by
  obtain ⟨y, r, h, hn, hi⟩ := allocRegion_ok hf
  have hp := fun p => RegionPtr.allocEmpty_genericPtr_iff p h
  refine ⟨y, r, by unfold Rewriter.createRegion; exact h, hf.step hn (fun o ho => ?_) (fun b hb => ?_) (fun q hq => ?_)⟩
  · have := (hp (.operation o)).1 ho; grind
  · have := (hp (.block b)).1 hb; grind
  · have := (hp (.region q)).1 hq; grind

theorem createBlockR_ok (hf : FreshR x) {ts : Array TypeAttr} {rg : RegionPtr} {h1 h2} :
    ∃ y r, Rewriter.createBlock x ts (some (.atEnd rg)) h1 h2 = some (y, r) ∧ FreshR y := by
  obtain ⟨y, r, h, hn, hi⟩ := allocBlock_ok hf
  have hnew : r.getParent! y = none := by grind
  have key : ∃ z, Rewriter.createBlock x ts (some (.atEnd rg)) h1 h2 = some (z, r) ∧ z.nextID = x.nextID + 1 := by
    simp only [Rewriter.createBlock]
    split
    · rename_i he; rw [h] at he; cases he
    · rename_i y' r' he
      rw [h] at he
      cases he
      obtain ⟨z, hz, hzn⟩ := insertBlock_ok (x := Rewriter.initBlockArguments y r ts 0 (by grind) (by grind)) (b := r) (rg := rg)
        (h1 := by grind) (h2 := by grind) (h3 := by grind) (by grind)
      refine ⟨z, by simp [hz], ?_⟩
      rw [hzn, nx_args r ts _ _ _ _ _ rfl, hn]
  obtain ⟨z, hz, hzn⟩ := key
  have hp := fun p => Rewriter.createBlock_inBounds p hz
  refine ⟨z, r, hz, hf.step hzn (fun o ho => ?_) (fun b hb => ?_) (fun q hq => ?_)⟩
  · have := (hp (.operation o)).1 ho; grind
  · have := (hp (.block b)).1 hb; grind
  · have := (hp (.region q)).1 hq; grind

theorem regions_ok {o : OperationPtr} {rs : Array RegionPtr} {n h1 h2 h3 h4} (h0 : o.getNumRegions! x = 0)
    (hr : rs = #[] ∨ ∃ r, rs = #[r] ∧ r.getParent! x = none) :
    ∃ y, Rewriter.initOpRegions x o rs n h1 h2 h3 h4 = some y ∧ y.nextID = x.nextID := by
  obtain rfl : n = 0 := by grind
  rcases hr with rfl | ⟨r, rfl, hr⟩
  · rw [Rewriter.initOpRegions.eq_1, dite_eq_left (by simp)]
    exact ⟨_, rfl, rfl⟩
  · rw [Rewriter.initOpRegions.eq_1, dite_eq_right (by simp)]
    dsimp only
    rw [dite_eq_left (by simpa using hr), Rewriter.initOpRegions.eq_1, dite_eq_left (by simp)]
    exact ⟨_, rfl, nx_pushRegion⟩

theorem createOpR_ok {D : Type} [HasOpInfo D] [HasDialect OpCode D] (hf : FreshR x) {ty : D} {pr : propertiesOf ty} {ts : Array TypeAttr} {vs : Array ValuePtr}
    {bs : Array BlockPtr} {rs : Array RegionPtr} {ip : Option InsertPoint} {h1 h2 h3 h4 h5}
    (hr : rs = #[] ∨ ∃ r, rs = #[r] ∧ r.getParent! x = none) (hip : ip = none ∨ ∃ b, ip = some (.atEnd b)) :
    ∃ y o, Rewriter.createOp x ty ts vs bs rs pr ip h1 h2 h3 h4 h5 = some (y, o) ∧ FreshR y := by
  obtain ⟨y, o, h, hn, hi⟩ := allocOp_ok hf ty pr
  have hin := fun p => OperationPtr.allocEmpty_genericPtr_iff p h
  have hpar : o.getParent! y = none := by grind
  have hreg : o.getNumRegions! y = 0 := by grind
  have hrp : ∀ r : RegionPtr, r.getParent! y = r.getParent! x := fun r => by grind
  have he : Rewriter.createEmptyOp x ty pr = some (y, o) := by unfold Rewriter.createEmptyOp; exact h
  simp only [Rewriter.createOp]
  split
  · rename_i h'; rw [he] at h'; cases h'
  · rename_i y' o' h'
    rw [he] at h'
    cases h'
    have hreg2 := regions_ok (x := Rewriter.initOpResults y o ts 0 (by grind) (by grind)) (o := o) (rs := rs)
        (h1 := by grind) (h2 := by grind) (h3 := by grind) (h4 := rfl) (by grind) (by simpa [hrp] using hr)
    split
    · rename_i h6
      obtain ⟨z, hz, _⟩ := hreg2
      rw [hz] at h6; cases h6
    · rename_i z h6
      have hz : z.nextID = x.nextID + 1 := by
        obtain ⟨z', hz, hzn⟩ := hreg2
        rw [hz] at h6; cases h6
        rw [hzn, nx_results o ts _ _ _ _ _ rfl, hn]
      have hin2 := fun p => Rewriter.initOpRegions_inBounds (ptr := p) h6
      have hopar : o.getParent! z = none := by
        rw [OperationPtr.getParent!_initOpRegions h6]; grind
      have hfz : FreshR z := hf.step hz
        (fun q hq => by have h7 := (hin2 (.operation q)).2 hq; have h8 := (hin (.operation q)).1; grind)
        (fun q hq => by have h7 := (hin2 (.block q)).2 hq; have h8 := (hin (.block q)).1; grind)
        (fun q hq => by have h7 := (hin2 (.region q)).2 hq; have h8 := (hin (.region q)).1; grind)
      split
      · rename_i ip'
        rcases hip with hip | ⟨b, hip⟩
        · cases hip
        · cases hip
          have hins := insertOp_ok (b := b) (o := o) (x := Rewriter.initBlockOperands
            (Rewriter.initOpOperands z o (by grind) vs (by grind) (by grind) vs.size (by grind)) o bs bs.size
            (by grind) (by grind) (by grind) (by grind)) (h1 := by grind) (h2 := by grind) (h3 := by grind) (by grind)
          obtain ⟨w, hw, hwn⟩ := hins
          split
          · rename_i h7; rw [hw] at h7; cases h7
          · rename_i w' h7
            have h9 := fun p => Rewriter.insertOp_inBounds_mono p h7
            rw [hw] at h7
            cases h7
            rw [nx_blockOperands, nx_operands] at hwn
            refine ⟨_, _, rfl, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
            · have := (h9 (.operation q)).1 hq; have := hfz.op q; grind
            · have := (h9 (.block q)).1 hq; have := hfz.blk q; grind
            · have := (h9 (.region q)).1 hq; have := hfz.reg q; grind
      · refine ⟨_, _, rfl, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
        · rw [nx_blockOperands, nx_operands]; have := hfz.op q; grind
        · rw [nx_blockOperands, nx_operands]; have := hfz.blk q; grind
        · rw [nx_blockOperands, nx_operands]; have := hfz.reg q; grind

section
variable {D : Type} [HasOpInfo D] [HasDialect OpCode D] {ty : D} {pr : propertiesOf ty} {ts : Array TypeAttr} {vs : Array ValuePtr}
  {bs : Array BlockPtr} {rs : Array RegionPtr} {ip : Option InsertPoint} {h1 h2 h3 h4 h5} {o : OperationPtr}

/-- The same as two facts on the result. -/
theorem createOpR_none (h : Rewriter.createOp x ty ts vs bs rs pr ip h1 h2 h3 h4 h5 = none) (hf : FreshR x)
    (hr : rs = #[] ∨ ∃ r, rs = #[r] ∧ r.getParent! x = none) (hip : ip = none ∨ ∃ b, ip = some (.atEnd b)) : False := by
  obtain ⟨_, _, h', _⟩ := createOpR_ok (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (ts := ts) (pr := pr) hf hr hip
  rw [h] at h'; cases h'

theorem createOpR_fresh (h : Rewriter.createOp x ty ts vs bs rs pr ip h1 h2 h3 h4 h5 = some (y, o)) (hf : FreshR x)
    (hr : rs = #[] ∨ ∃ r, rs = #[r] ∧ r.getParent! x = none) (hip : ip = none ∨ ∃ b, ip = some (.atEnd b)) : FreshR y := by
  obtain ⟨_, _, h', hy⟩ := createOpR_ok (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (ts := ts) (pr := pr) hf hr hip
  rw [h] at h'; cases h'; exact hy
end

theorem createBlockR_none {ts : Array TypeAttr} {rg : RegionPtr} {h1 h2}
    (h : Rewriter.createBlock x ts (some (.atEnd rg)) h1 h2 = none) (hf : FreshR x) : False := by
  obtain ⟨_, _, h', _⟩ := createBlockR_ok hf (h1 := h1) (h2 := h2)
  rw [h] at h'; cases h'

theorem createBlockR_fresh {ts : Array TypeAttr} {rg : RegionPtr} {b : BlockPtr} {h1 h2}
    (h : Rewriter.createBlock x ts (some (.atEnd rg)) h1 h2 = some (y, b)) (hf : FreshR x) : FreshR y := by
  obtain ⟨_, _, h', hy⟩ := createBlockR_ok hf (h1 := h1) (h2 := h2)
  rw [h] at h'; cases h'; exact hy

/-! ## The empty module -/

/-- The new block of an empty region is its first one. -/
theorem createBlockR_first {ts : Array TypeAttr} {rg : RegionPtr} {b : BlockPtr} {h1 h2}
    (h : Rewriter.createBlock x ts (some (.atEnd rg)) h1 h2 = some (y, b)) (hl : rg.getLastBlock! x = none)
    (o : OperationPtr) (ho : o.getRegion! x 0 = rg) : (o.getRegion! y 0).getFirstBlock! y = some b := by
  have hrg : rg.InBounds x := by simpa [Option.maybe, BlockInsertPoint.InBounds] using h2
  simp only [Rewriter.createBlock] at h
  split at h
  · cases h
  · rename_i x1 b1 ha
    simp only [Option.bind_eq_bind, Option.bind] at h
    split at h
    · cases h
    · rename_i x2 hi
      cases h
      have h3 : o.getRegion! y 0 = rg := by
        rw [OperationPtr.getRegion!_insertBlock hi, OperationPtr.getRegion!_initBlockArguments,
          OperationPtr.getRegion!_BlockPtr_allocEmpty ha, ho]
      rw [h3]
      grind

theorem create_steps {x1 x2 x3 : IRContext OpCode} {rg : RegionPtr} {mop : OperationPtr} {mb : BlockPtr}
    {pr : propertiesOf Builtin.module} {a1 a2 a3 a4 a5 a6 a7} (h1 : Rewriter.createRegion x = some (x1, rg)) (hf : FreshR x1)
    (h2 : Rewriter.createOp x1 Builtin.module #[] #[] #[] #[rg] pr none a1 a2 a3 a4 a5 = some (x2, mop))
    (h3 : Rewriter.createBlock x2 #[] (some (.atEnd rg)) a6 a7 = some (x3, mb)) :
    (mop.getRegion! x3 0).getFirstBlock! x3 = some mb ∧ mb.InBounds x3 ∧ FreshR x3 := by
  have hp1 : rg.getParent! x1 = none := by grind
  have hf2 := createOpR_fresh h2 hf (.inr ⟨rg, rfl, hp1⟩) (.inl rfl)
  have h4 : rg.getLastBlock! x2 = none := by grind
  have h5 : mop.getRegion! x2 0 = rg := by grind
  exact ⟨createBlockR_first h3 h4 mop h5, (Rewriter.createBlock_inBounds (.block mb) h3).2 (by simp),
    createBlockR_fresh h3 hf2⟩

theorem empty_fresh : FreshR (IRContext.empty OpCode) :=
  ⟨fun o h => by simp [OperationPtr.InBounds, IRContext.empty] at h,
    fun o h => by simp [BlockPtr.InBounds, IRContext.empty] at h,
    fun o h => by simp [RegionPtr.InBounds, IRContext.empty] at h⟩

/-- VeIR makes its empty module. -/
theorem createR_ok : ∃ x mop mb, IRContext.create OpCode = some (x, mop) ∧
    (mop.getRegion! x 0).getFirstBlock! x = some mb ∧ mb.InBounds x ∧ FreshR x := by
  obtain ⟨x1, rg, h1, hf1⟩ := createRegionR_ok empty_fresh
  have hp1 : rg.getParent! x1 = none := by grind
  unfold IRContext.create
  split
  · rename_i he; rw [h1] at he; cases he
  · rename_i x1' rg' he
    obtain ⟨rfl, rfl⟩ : x1 = x1' ∧ rg = rg' := by rw [h1] at he; simpa using he
    split
    · rename_i h2; exact (createOpR_none h2 hf1 (.inr ⟨rg, rfl, hp1⟩) (.inl rfl)).elim
    · rename_i x2 mop h2
      have hf2 := createOpR_fresh h2 hf1 (.inr ⟨rg, rfl, hp1⟩) (.inl rfl)
      split
      · rename_i h3; exact (createBlockR_none h3 hf2).elim
      · rename_i x3 mb h3
        exact ⟨x3, mop, mb, rfl, create_steps h1 hf1 h2 h3⟩

end Middle.Inline.Accept
