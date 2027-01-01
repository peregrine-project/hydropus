import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Hyd.Route

/-!
# The check of the text, each table once

`listing` reads the size of an array after it has pushed an element, so the array is copied at each operation. `listingF` reads it before.
The functions of the passes on λpure are in `Fast/Passes.lean`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast

/-! ## The comparison of two modules -/

open Veir PureVeir.Compiler PureVeir.Proof Middle.RouteRR.RcM

/-- `Listing.addOps`, which reads the size before the push. -/
def addOpsF (l : Listing) (os : List OperationPtr) : Listing :=
  os.foldl (fun ⟨ops, blocks, counts, opPos, blockPos⟩ o =>
    let n := ops.size
    let opPos := opPos.insert o.id n
    ⟨ops.push o, blocks, counts, opPos, blockPos⟩) l

@[csimp] theorem addOps_csimp : @Listing.addOps = @addOpsF := rfl

/-- `listing`, which reads the size before the push. -/
def listingF (c : WfIRContext OpCode) (mop : OperationPtr) : Listing :=
  let fuel := 100000000
  let tops := blocksFrom c.raw fuel ((mop.getRegion! c.raw 0).getFirstBlock! c.raw)
  let fns := tops.flatMap fun β => opsFrom c.raw fuel (β.getFirstOp! c.raw)
  fns.foldl (fun l f =>
    let bs := blocksFrom c.raw fuel ((f.getRegion! c.raw 0).getFirstBlock! c.raw)
    let ⟨ops, blocks, counts, opPos, blockPos⟩ := l.addOps [f]
    bs.foldl (fun ⟨ops, blocks, counts, opPos, blockPos⟩ β =>
      let os := opsFrom c.raw fuel (β.getFirstOp! c.raw)
      let n := blocks.size
      let blockPos := blockPos.insert β.id n
      Listing.addOps ⟨ops, blocks.push β, counts.push os.length, opPos, blockPos⟩ os) ⟨ops, blocks, counts.push bs.length, opPos, blockPos⟩) {}

@[csimp] theorem listing_csimp : @listing = @listingF := rfl

/-- The first block that differs. -/
@[noinline] def badBlock (c c' : WfIRContext OpCode) (l l' : Listing) : Option Nat :=
  (List.range l.blocks.size).find? fun i => !sameBlock c c' l.blocks[i]! l'.blocks[i]!

/-- The first operation that differs. -/
@[noinline] def badOp (c c' : WfIRContext OpCode) (l l' : Listing) : Option Nat :=
  (List.range l.ops.size).find? fun i => !sameOp c c' l l' l.ops[i]! l'.ops[i]!

/-- `moduleDiff` with its two loops as functions. In the code of `moduleDiff` each step of the loops compares the lists `counts` again. -/
def moduleDiffF (c : WfIRContext OpCode) (mop : OperationPtr) (c' : WfIRContext OpCode) (mop' : OperationPtr) : Option String :=
  let l := listing c mop
  let l' := listing c' mop'
  if l.counts ≠ l'.counts then some "different numbers of functions, blocks or operations"
  else
    match badBlock c c' l l' with
    | some i => some s!"block {i}"
    | none => (badOp c c' l l').map fun i => s!"operation {i}"

@[csimp] theorem moduleDiff_csimp : @moduleDiff = @moduleDiffF := rfl

end Middle.Inline.Hyd.Fast
