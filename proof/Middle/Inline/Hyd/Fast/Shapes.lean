import Middle.Inline.Big.Used
import Middle.Inline.Hyd.Fast.Chain

/-!
# The checks of the built module, with tables

The check of the shapes (`funcShapedB`, `funcShapedA`) looks up the value of each operand in the list of all names of the function, and compares each value with
each other one. The check of the part of the module (`funcSameB`) looks up each pair of operands in the list of all pairs. So both take quadratic time in the length of a function.
Here the names, the labels and the pairs are in hash tables.

* `funcShapedB_csimp`, `funcShapedA_csimp`: the two checks of the shapes. `rcParsedL_csimp`, `ownShapesB_csimp`: their callers; the table of the functions is computed once.
* `funcSameB_csimp`: the comparison of two functions; `partB_csimp`: its caller.
-/

open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink PureVeir.Proof.Loop

namespace Middle.Inline.Hyd.Fast

/-! ## The shapes -/

theorem vmL_tab (L : List (String × ValuePtr)) : (fun s => (assocTab L)[s]?) = vmL L := by
  funext s; exact assocTab_get L s

theorem ptrL_tab (P : List (String × BlockPtr)) : (fun s => (assocTab P)[s]?) = ptrL P := by
  funext s; exact assocTab_get P s

section
variable {vctx : WfIRContext OpCode}

/-- What `funcShapedB` and `funcShapedA` ask of the operation of the function, with a function for the labels. -/
def headB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fn : MFunc) (ptr : String → Option BlockPtr) : Bool :=
  match M.functions[sym fn.name]? with
  | some f => decide (f.1.getNumRegions vctx.raw f.2.1 = 1) &&
      (match fn.blocks with
        | b0 :: _ =>
          match ptr b0.label with
          | some β0 => decide (β0.InBounds vctx.raw) &&
              decide (((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0) &&
              decide (∀ j (h : j < fn.params.length),
                (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])
          | none => false
        | [] => false)
  | none => false

/-- `funcShapedB` with tables. -/
def funcShapedBF (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fn : MFunc)
    (L : List (String × ValuePtr)) (P : List (String × BlockPtr)) : Bool :=
  let vt := assocTab L
  let pt := assocTab P
  nodupF (L.map (·.2)) {} && fn.blocks.all (blockShapedB (vctx := vctx) T ty (fun s => vt[s]?) (fun s => pt[s]?)) && headB M T fn (fun s => pt[s]?)

/-- `funcShapedA` with tables. -/
def funcShapedAF (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fn : MFunc)
    (L : List (String × ValuePtr)) (P : List (String × BlockPtr)) : Bool :=
  let vt := assocTab L
  let pt := assocTab P
  nodupF (L.map (·.2)) {} && fn.blocks.all (blockShapedA (vctx := vctx) T ty (fun s => vt[s]?) (fun s => pt[s]?)) && headB M T fn (fun s => pt[s]?)

end

@[csimp] theorem funcShapedB_csimp : @funcShapedB = @funcShapedBF := by
  funext vctx M T ty fn L P
  simp only [funcShapedBF, vmL_tab, ptrL_tab, nodupF_eq]
  rfl

@[csimp] theorem funcShapedA_csimp : @funcShapedA = @funcShapedAF := by
  funext vctx M T ty fn L P
  simp only [funcShapedAF, vmL_tab, ptrL_tab, nodupF_eq]
  rfl

/-- `rcParsedL` with the table of the functions computed once. -/
def rcParsedLF {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (alc on lp : Bool) (t : List (ByteArray × MFunc))
    (C : Compiled) : Bool :=
  let ty := RcLink.tyRC (RcMain.fueled 0 (tableLT alc on lp t))
  C.module.funcs.all fun fn => fn.blocks.isEmpty ||
    if fn.name ∈ RcLink.rtBodies then funcShapedA M T tyPtrAll fn (vmList M fn) (ptrList M fn)
    else funcShapedB M T ty fn (vmList M fn) (ptrList M fn)

@[csimp] theorem rcParsedL_csimp : @rcParsedL = @rcParsedLF := rfl

def ownShapesBF := unfolded% PureVeir.Proof.NumAlloc.ownShapesB []
@[csimp] theorem ownShapesB_csimp : @PureVeir.Proof.NumAlloc.ownShapesB = @ownShapesBF := rfl

/-! ## The part of the module -/

open PureVeir.Proof.Used

section
variable (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (pv : ValuePtr → ValuePtr → Bool) (pb : BlockPtr → BlockPtr → Bool)

/-- `opSameB` with functions for the pairs. -/
def opSameG (o o' : OperationPtr) : Bool :=
  decide (o.InBounds ctx.raw) && decide (o'.InBounds ctx'.raw) && decide (o'.getOpType! ctx'.raw = o.getOpType! ctx.raw) &&
    keepOp (o.getOpType! ctx.raw) &&
    decide (o'.getProperties! ctx'.raw (o.getOpType! ctx.raw) = o.getProperties! ctx.raw (o.getOpType! ctx.raw)) &&
    decide (o'.getResultTypes! ctx'.raw = o.getResultTypes! ctx.raw) && decide (o'.getNumResults! ctx'.raw = o.getNumResults! ctx.raw) &&
    ((List.range (o.getNumResults! ctx.raw)).all fun i => pv (.opResult (o.getResult i)) (.opResult (o'.getResult i))) &&
    allPairs pv (o.getOperands! ctx.raw).toList (o'.getOperands! ctx'.raw).toList &&
    allPairs pb (o.getSuccessors! ctx.raw).toList (o'.getSuccessors! ctx'.raw).toList &&
    calleeInB K (o.getOpType! ctx.raw) (o.getProperties! ctx.raw (o.getOpType! ctx.raw))

/-- `chainSameB` with functions for the pairs. -/
def chainSameG : Nat → OperationPtr → OperationPtr → Bool
  | 0, _, _ => false
  | n + 1, o, o' => opSameG ctx ctx' K pv pb o o' &&
    match o.getNextOp! ctx.raw, o'.getNextOp! ctx'.raw with
    | some q, some q' => chainSameG n q q'
    | none, none => true
    | _, _ => false

/-- `blockSameB` with functions for the pairs. -/
def blockSameG (n : Nat) (b b' : BlockPtr) : Bool :=
  decide (b.InBounds ctx.raw) && decide (b'.InBounds ctx'.raw) && decide (b'.getNumArguments! ctx'.raw = b.getNumArguments! ctx.raw) &&
    ((List.range (b.getNumArguments! ctx.raw)).all fun i => pv (.blockArgument (b.getArgument i)) (.blockArgument (b'.getArgument i))) &&
    match b.getFirstOp! ctx.raw, b'.getFirstOp! ctx'.raw with
    | some o, some o' => chainSameG ctx ctx' K pv pb n o o'
    | _, _ => false
end

theorem opSameG_eq (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (o o' : OperationPtr) :
    opSameG ctx ctx' K (fun v v' => decide ((v, v') ∈ L)) (fun b b' => decide ((b, b') ∈ B)) o o' = opSameB ctx ctx' K L B o o' := rfl

theorem chainSameG_eq (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) :
    ∀ (n : Nat) (o o' : OperationPtr),
      chainSameG ctx ctx' K (fun v v' => decide ((v, v') ∈ L)) (fun b b' => decide ((b, b') ∈ B)) n o o' = chainSameB ctx ctx' K L B n o o'
  | 0, _, _ => rfl
  | n + 1, o, o' => by
    rw [chainSameG, chainSameB, opSameG_eq]
    congr 1
    split <;> simp_all [chainSameG_eq ctx ctx' K L B n]

theorem blockSameG_eq (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr)) (n : Nat)
    (b b' : BlockPtr) :
    blockSameG ctx ctx' K (fun v v' => decide ((v, v') ∈ L)) (fun b b' => decide ((b, b') ∈ B)) n b b' = blockSameB ctx ctx' K L B n b b' := by
  unfold blockSameG blockSameB
  simp only [chainSameG_eq]
  rfl

theorem setOf_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] [DecidableEq α] (L : List α) (x : α) :
    (Std.HashSet.ofList L).contains x = decide (x ∈ L) := by
  rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]

/-- `valsB` with sets. -/
def valsBF (ctx ctx' : WfIRContext OpCode) (L : List (ValuePtr × ValuePtr)) : Bool :=
  nodupF (L.map (·.1)) {} && nodupF (L.map (·.2)) {} && L.all fun p => decide (p.2.getType! ctx'.raw = p.1.getType! ctx.raw)

@[csimp] theorem valsB_csimp : @valsB = @valsBF := by
  funext ctx ctx' L
  simp only [valsBF, nodupF_eq]
  rfl

/-- `funcSameLB` with sets of the pairs. -/
def funcSameLBF {ctx ctx' : WfIRContext OpCode} (K : List ByteArray) (n : Nat) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr))
    (f : Fn ctx) (f' : Fn ctx') : Bool :=
  let SL := Std.HashSet.ofList L
  let SB := Std.HashSet.ofList B
  valsB ctx ctx' L && (B.all fun p => blockSameG ctx ctx' K (fun v v' => SL.contains (v, v')) (fun b b' => SB.contains (b, b')) n p.1 p.2) &&
    decide (f.1.getNumRegions ctx.raw f.2.1 = 1) && decide (f'.1.getNumRegions ctx'.raw f'.2.1 = 1) &&
    match ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! ctx.raw, ((ModuleEnv.funcOp f').getFunctionBody!).getFirstBlock! ctx'.raw with
    | some b, some b' => SB.contains (b, b')
    | _, _ => false

@[csimp] theorem funcSameLB_csimp : @funcSameLB = @funcSameLBF := by
  funext ctx ctx' K n L B f f'
  simp only [funcSameLBF, setOf_mem, blockSameG_eq]
  rfl

/-- `funcSameB` with the pairs of the blocks computed once. -/
def funcSameBF := unfolded% funcSameB []
@[csimp] theorem funcSameB_csimp : @funcSameB = @funcSameBF := rfl

def usedBF := unfolded% usedB []
@[csimp] theorem usedB_csimp : @usedB = @usedBF := rfl

/-- `onlyB` with a set of the names. -/
def onlyBF {ctx : WfIRContext OpCode} (K : List ByteArray) (M : ModuleEnv ctx) : Bool :=
  let S := Std.HashSet.ofList K
  (M.functions.keys.all fun s => S.contains s) && M.globals.all fun g => S.contains g.1

@[csimp] theorem onlyB_csimp : @onlyB = @onlyBF := by
  funext ctx K M
  simp only [onlyBF, setOf_mem]
  rfl

def partBF := unfolded% partB []
@[csimp] theorem partB_csimp : @partB = @partBF := rfl

end Middle.Inline.Hyd.Fast
