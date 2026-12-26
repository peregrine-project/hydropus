import Middle.RouteRR.RcM.Env
import PureVeir.Proof.ShapesB

/-!
# The built module against the printed text

The module that is compiled to machine code is the text `C.module.print`. The theorems of `RcM/Front.lean` are about
`buildModule C.module`. `checkedText` is the link, a computation and not a theorem: it returns the text only if VeIR's
parser reads from it a module that is the built one up to the names of operations and blocks.

`moduleDiff` compares, in the order of the text: the functions, their blocks and block arguments with the types, and for
each operation the opcode, the properties, the attributes, the result types, the operands and the targets. An operand is
the pair of the position of its definition and its index.
-/

open Veir PureVeir.Compiler PureVeir.Proof

namespace Middle.RouteRR.RcM

/-- The operations and the blocks of a module in the order of the text, each with its position, and for each function
the number of its blocks and for each block the number of its operations. -/
structure Listing where
  ops : Array OperationPtr := #[]
  blocks : Array BlockPtr := #[]
  counts : Array Nat := #[]
  opPos : Std.HashMap Nat Nat := {}
  blockPos : Std.HashMap Nat Nat := {}

/-- The operations of a list, added to a listing. -/
def Listing.addOps (l : Listing) (os : List OperationPtr) : Listing :=
  os.foldl (fun l o => { l with ops := l.ops.push o, opPos := l.opPos.insert o.id l.ops.size }) l

/-- The listing of the module `mop`. -/
def listing (c : WfIRContext OpCode) (mop : OperationPtr) : Listing :=
  let fuel := 100000000
  let tops := blocksFrom c.raw fuel ((mop.getRegion! c.raw 0).getFirstBlock! c.raw)
  let fns := tops.flatMap fun β => opsFrom c.raw fuel (β.getFirstOp! c.raw)
  fns.foldl (fun l f =>
    let bs := blocksFrom c.raw fuel ((f.getRegion! c.raw 0).getFirstBlock! c.raw)
    let l := l.addOps [f]
    let l := { l with counts := l.counts.push bs.length }
    bs.foldl (fun l β =>
      let os := opsFrom c.raw fuel (β.getFirstOp! c.raw)
      let l := { l with blocks := l.blocks.push β, blockPos := l.blockPos.insert β.id l.blocks.size,
                        counts := l.counts.push os.length }
      l.addOps os) l) {}

/-- A value by the position of its definition. -/
def Listing.value (l : Listing) : ValuePtr → Bool × Option Nat × Nat
  | .opResult r => (true, l.opPos[r.op.id]?, r.index)
  | .blockArgument a => (false, l.blockPos[a.block.id]?, a.index)

/-- The operations at one position agree. -/
def sameOp (c c' : WfIRContext OpCode) (l l' : Listing) (o o' : OperationPtr) : Bool :=
  let k := o.getOpType! c.raw
  decide (o'.getOpType! c'.raw = k) && decide (o.getProperties! c.raw k = o'.getProperties! c'.raw k) &&
    decide (o.getAttributes! c.raw = o'.getAttributes! c'.raw) &&
    decide (o.getResultTypes! c.raw = o'.getResultTypes! c'.raw) &&
    decide ((o.getOperands! c.raw).map l.value = (o'.getOperands! c'.raw).map l'.value) &&
    decide ((o.getSuccessors! c.raw).map (l.blockPos[·.id]?) = (o'.getSuccessors! c'.raw).map (l'.blockPos[·.id]?))

/-- The blocks at one position have arguments of the same types. -/
def sameBlock (c c' : WfIRContext OpCode) (β β' : BlockPtr) : Bool :=
  let n := β.getNumArguments! c.raw
  decide (β'.getNumArguments! c'.raw = n) && (List.range n).all fun i =>
    decide ((ValuePtr.blockArgument (β.getArgument i)).getType! c.raw =
      (ValuePtr.blockArgument (β'.getArgument i)).getType! c'.raw)

/-- **The first difference of two modules**, up to the names of operations and blocks. -/
def moduleDiff (c : WfIRContext OpCode) (mop : OperationPtr) (c' : WfIRContext OpCode) (mop' : OperationPtr) :
    Option String :=
  let l := listing c mop
  let l' := listing c' mop'
  if l.counts ≠ l'.counts then some "different numbers of functions, blocks or operations"
  else
    match (List.range l.blocks.size).find? fun i => !sameBlock c c' l.blocks[i]! l'.blocks[i]! with
    | some i => some s!"block {i}"
    | none => ((List.range l.ops.size).find? fun i => !sameOp c c' l l' l.ops[i]! l'.ops[i]!).map fun i =>
        s!"operation {i}"

/-- **The text for LLVM, if it is the text of the built module.** -/
def checkedText (C : Compiled) : Except String String :=
  let txt := C.module.print
  match PureVeirTest.VeirCheck.parseModule txt, buildModule C.module with
  | .ok (c, mop), some b =>
    match moduleDiff c mop b.ctx b.mop with
    | none => .ok txt
    | some d => .error s!"the text and the built module differ: {d}"
  | .error e, _ => .error s!"VeIR does not parse the text: {e}"
  | .ok _, none => .error "buildModule gives no module"

end Middle.RouteRR.RcM
