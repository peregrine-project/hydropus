import Middle.RouteRR.RcM.Build

/-!
# What the later steps of the builder keep

`Ext c c'`: the context `c'` contains the operations, blocks, regions and values of `c` with the same data; an
operation that has a successor keeps it, a block that has a first operation keeps it, a region that has a first
block keeps it. All facts in the shape of a function have this form, so they are proved once, when the operation is
created, and carried to the final context by `Ext`. There is no invariant on whole chains.

* `Ext.refl`, `Ext.trans`; `ext_createRegion`.
* `IsOp c o d`: `o` is in `c` the operation that `d` describes. `emit_spec`: what `emit` returns.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

/-- The data of one operation are the same in both contexts. -/
structure SameOp (c c' : WfIRContext OpCode) (o : OperationPtr) : Prop where
  inb : o.InBounds c'.raw
  type : o.getOpType! c'.raw = o.getOpType! c.raw
  props : ∀ k : OpCode, o.getProperties! c'.raw k = o.getProperties! c.raw k
  operands : o.getOperands! c'.raw = o.getOperands! c.raw
  numRes : o.getNumResults! c'.raw = o.getNumResults! c.raw
  resTypes : o.getResultTypes! c'.raw = o.getResultTypes! c.raw
  succs : o.getSuccessors! c'.raw = o.getSuccessors! c.raw
  numRegs : o.getNumRegions! c'.raw = o.getNumRegions! c.raw
  region : o.getRegion! c'.raw 0 = o.getRegion! c.raw 0
  next : ∀ o', o.getNextOp! c.raw = some o' → o.getNextOp! c'.raw = some o'

/-- **`c'` extends `c`.** -/
structure Ext (c c' : WfIRContext OpCode) : Prop where
  op : ∀ {o : OperationPtr}, o.InBounds c.raw → SameOp c c' o
  blk : ∀ {β : BlockPtr}, β.InBounds c.raw → β.InBounds c'.raw
  nargs : ∀ {β : BlockPtr}, β.InBounds c.raw → β.getNumArguments! c'.raw = β.getNumArguments! c.raw
  first : ∀ {β : BlockPtr}, β.InBounds c.raw → ∀ o, β.getFirstOp! c.raw = some o → β.getFirstOp! c'.raw = some o
  val : ∀ {v : ValuePtr}, v.InBounds c.raw → v.InBounds c'.raw
  ty : ∀ {v : ValuePtr}, v.InBounds c.raw → v.getType! c'.raw = v.getType! c.raw
  reg : ∀ {r : RegionPtr}, r.InBounds c.raw → r.InBounds c'.raw
  rfirst : ∀ {r : RegionPtr}, r.InBounds c.raw → ∀ β, r.getFirstBlock! c.raw = some β →
    r.getFirstBlock! c'.raw = some β

variable {c c' c'' : WfIRContext OpCode}

theorem Ext.refl (c : WfIRContext OpCode) : Ext c c :=
  ⟨fun h => ⟨h, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩, id, fun _ => rfl, fun _ _ h => h,
    id, fun _ => rfl, id, fun _ _ h => h⟩

theorem SameOp.trans {o : OperationPtr} (h : SameOp c c' o) (h' : SameOp c' c'' o) : SameOp c c'' o :=
  ⟨h'.inb, h'.type.trans h.type, fun k => (h'.props k).trans (h.props k), h'.operands.trans h.operands,
    h'.numRes.trans h.numRes, h'.resTypes.trans h.resTypes, h'.succs.trans h.succs, h'.numRegs.trans h.numRegs,
    h'.region.trans h.region, fun o' ho => h'.next o' (h.next o' ho)⟩

theorem Ext.trans (h : Ext c c') (h' : Ext c' c'') : Ext c c'' :=
  ⟨fun ho => (h.op ho).trans (h'.op (h.op ho).inb), fun hb => h'.blk (h.blk hb),
    fun hb => (h'.nargs (h.blk hb)).trans (h.nargs hb), fun hb o ho => h'.first (h.blk hb) o (h.first hb o ho),
    fun hv => h'.val (h.val hv), fun hv => (h'.ty (h.val hv)).trans (h.ty hv), fun hr => h'.reg (h.reg hr),
    fun hr β hβ => h'.rfirst (h.reg hr) β (h.rfirst hr β hβ)⟩

/-! ## Creating an operation at the end of a block -/

/-- The operation `o` is what `d` describes, with the regions `rs`. -/
structure IsOp (c : WfIRContext OpCode) (o : OperationPtr) (d : OpD) (rs : List RegionPtr) : Prop where
  inb : o.InBounds c.raw
  type : o.getOpType! c.raw = .llvm d.code
  props : o.getProperties! c.raw (OpCode.llvm d.code) = d.props
  operands : o.getOperands! c.raw = d.args.toArray
  numRes : o.getNumResults! c.raw = d.res.toList.length
  resTypes : o.getResultTypes! c.raw = (d.res.toList.map fun q => Tm q.2).toArray
  succs : o.getSuccessors! c.raw = d.succs.toArray
  numRegs : o.getNumRegions! c.raw = rs.length
  region : ∀ r, rs = [r] → o.getRegion! c.raw 0 = r

theorem IsOp.ext {o : OperationPtr} {d : OpD} {rs : List RegionPtr} (h : IsOp c o d rs) (he : Ext c c') :
    IsOp c' o d rs := by
  have s := he.op h.inb
  exact ⟨s.inb, s.type.trans h.type, (s.props _).trans h.props, s.operands.trans h.operands,
    s.numRes.trans h.numRes, s.resTypes.trans h.resTypes, s.succs.trans h.succs, s.numRegs.trans h.numRegs,
    fun r hr => s.region.trans (h.region r hr)⟩

/-- What a successful `emit` gives. -/
structure Emitted (c : WfIRContext OpCode) (β : BlockPtr) (d : OpD) (rs : List RegionPtr)
    (c' : WfIRContext OpCode) (o : OperationPtr) : Prop where
  ext : Ext c c'
  isOp : IsOp c' o d rs
  fresh : ¬ o.InBounds c.raw
  last : β.getLastOp! c'.raw = some o
  first : β.getLastOp! c.raw = none → β.getFirstOp! c'.raw = some o
  link : ∀ p, β.getLastOp! c.raw = some p → p.InBounds c.raw ∧ p.getNextOp! c'.raw = some o
  other : ∀ β', β' ≠ β → β'.getLastOp! c'.raw = β'.getLastOp! c.raw
  args : ∀ v ∈ d.args, v.InBounds c.raw
  sucIn : ∀ b ∈ d.succs, b.InBounds c.raw

theorem emit_spec {β : BlockPtr} {d : OpD} {rs : List RegionPtr} {o : OperationPtr}
    (h : emit c β d rs = some (c', o)) : Emitted c β d rs c' o := by
  unfold emit at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      split at h
      · rename_i h3
        split at h
        · rename_i h4
          have hnew := WfRewriter.createOp_new_inBounds _ h
          have hold := WfRewriter.createOp_new_not_inBounds _ h
          have hlast : ∀ p, β.getLastOp! c.raw = some p → p.InBounds c.raw ∧ p.getNextOp! c.raw = none := by
            intro p hp
            have hpin : p.InBounds c.raw := by grind
            exact ⟨hpin, ((IRContext.WellFormed.lastOp!_eq_some_iff h4 hpin c.wellFormed).1 hp).2⟩
          refine ⟨⟨fun {p} hp => ?_, fun hb => ?_, fun _ => ?_, fun {b} hb p hp => ?_, fun hv => ?_, fun {v} hv => ?_,
              fun hr => ?_, fun hr b hb => ?_⟩, ⟨hnew, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hold, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hne : p ≠ o := fun e => hold (e ▸ hp)
            refine ⟨?_, ?_, fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;> grind
          all_goals grind
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Creating a region and a block -/

theorem ext_createRegion {r : RegionPtr} (h : WfRewriter.createRegion c = some (c', r)) :
    Ext c c' ∧ r.InBounds c'.raw ∧ r.getFirstBlock! c'.raw = none ∧
      ∀ β : BlockPtr, β.getLastOp! c'.raw = β.getLastOp! c.raw := by
  have hold := WfRewriter.createRegion_new_not_inBounds h
  have hnew := WfRewriter.createRegion_new_inBounds h
  have hm := fun p => WfRewriter.createRegion_genericPtr_mono (ptr := p) h
  simp only [WfRewriter.createRegion] at h
  refine ⟨⟨fun {p} hp => ⟨?_, ?_, fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩, fun hb => ?_, fun _ => ?_,
    fun {b} hb p hp => ?_, fun hv => ?_, fun {v} hv => ?_, fun hr => ?_, fun hr b hb => ?_⟩, hnew, ?_, fun β => ?_⟩
  all_goals grind

end Middle.RouteRR.RcM
