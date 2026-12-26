import E2E.Emitter
import PureVeir.Proof.ShapesA

/-!
# VeIR's module, built from the emitted module by a total function

`buildModule m` makes with VeIR's own rewriter the module that VeIR's parser reads from `m.print`, without the
text. The parser is `partial` and has no equations; `buildModule` is structural.

* `opD`, `termD`: what VeIR operation a model operation becomes: opcode, properties, operands, result, targets
  (`OpD`). They are `none` outside the fragment of `opShapedA` and `termShapedB`, for an unknown name or label,
  and for an operand whose declared type is not the type of its definition; the parser refuses the last two.
* `emit`: one `WfRewriter.createOp` at the end of a block.
* `buildFunc`: a region, then all blocks of the function with their arguments, then the operations in the order
  of the text, then the `llvm.func`. A name or a label that is defined twice gives `none`, as in the parser.
* `buildModule`, `Built.env`: the module, and its environment with the externals of the test harness.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)

namespace Middle.RouteRR.RcM

/-- The names in scope: the VeIR value and the declared type. -/
abbrev Names := List (String × ValuePtr × MTy)

/-- The labels of the function: the VeIR block and the types of its arguments. -/
abbrev Labels := List (String × BlockPtr × List MTy)

/-- The value of a typed operand. -/
def valOf (L : Names) (a : MArg) : Option ValuePtr :=
  match L.lookup a.1 with
  | some (p, t) => if t = a.2 then some p else none
  | none => none

/-- The block of a label whose block has arguments of the types `ts`. -/
def blkOf (P : Labels) (l : String) (ts : List MTy) : Option BlockPtr :=
  match P.lookup l with
  | some (β, ts') => if ts' = ts then some β else none
  | none => none

/-- A VeIR operation to create. -/
structure OpD where
  code : Llvm
  props : propertiesOf (OpCode.llvm code)
  args : List ValuePtr
  res : Option (String × MTy) := none
  succs : List BlockPtr := []

/-- An `i32` array property. -/
def arr32 (vs : List Int) : DenseArrayAttr := ⟨IntegerType.signless 32, vs.toArray⟩

/-- The properties of a binary operation without flags. -/
def binopProps : (c : Llvm) → Option (propertiesOf (OpCode.llvm c))
  | .add => some (⟨false, false⟩ : NswNuwProperties)
  | .sub => some (⟨false, false⟩ : NswNuwProperties)
  | .mul => some (⟨false, false⟩ : NswNuwProperties)
  | .shl => some (⟨false, false⟩ : NswNuwProperties)
  | .lshr => some (⟨false⟩ : ExactProperties)
  | .udiv => some (⟨false⟩ : ExactProperties)
  | .or => some (⟨false⟩ : DisjointProperties)
  | .and => some ()
  | .xor => some ()
  | .urem => some ()
  | _ => none

def loadProps : LoadProperties :=
  { alignment := ⟨1, IntegerType.signless 64⟩, volatile_ := false, nontemporal := false, invariant := false,
    invariantGroup := false, syncscope := none, access_groups := .empty, alias_scopes := .empty,
    noalias_scopes := .empty, tbaa := .empty }

def storeProps : StoreProperties :=
  { alignment := ⟨1, IntegerType.signless 64⟩, volatile_ := false, nontemporal := false,
    invariantGroup := false, syncscope := none, access_groups := .empty, alias_scopes := .empty,
    noalias_scopes := .empty, tbaa := .empty }

def gepProps (off : Int) : GetelementptrProperties :=
  { rawConstantIndices := arr32 [off], elem_type := Tm (.i 8), noWrapFlags := ⟨0, IntegerType.signless 32⟩ }

/-- The reference to the symbol of `f` as the emitter prints it; `none` if VeIR does not read the symbol of `f`
back from that text. -/
def refOf (f : String) : Option FlatSymbolRefAttr :=
  if (⟨symRef f⟩ : FlatSymbolRefAttr).getName? = some (sym f) then some ⟨symRef f⟩ else none

theorem refOf_getName {f : String} {r : FlatSymbolRefAttr} (h : refOf f = some r) :
    r.getName? = some (sym f) := by
  unfold refOf at h
  split at h
  · rename_i hn; cases h; exact hn
  · cases h

/-- The VeIR operation of a model operation. -/
def opD (L : Names) : MOp → Option OpD
  | .const r (.i w) v =>
    some { code := .mlir__constant, args := [], res := some (r, .i w),
           props := (⟨.integer ⟨signedOf w v, IntegerType.signless w⟩⟩ : LLVMConstantProperties) }
  | .const _ .ptr _ => none
  | .binop r op (.i w) a b =>
    match binopCode op with
    | some c =>
      match binopProps c, valOf L (a, .i w), valOf L (b, .i w) with
      | some pr, some p, some q => some { code := c, props := pr, args := [p, q], res := some (r, .i w) }
      | _, _, _ => none
    | none => none
  | .binop _ _ .ptr _ _ => none
  | .icmp r pred (.i w) a b =>
    match LLVM.IntPred.fromNat pred, valOf L (a, .i w), valOf L (b, .i w) with
    | some pr, some p, some q =>
      some { code := .icmp, props := (⟨pr⟩ : IcmpProperties), args := [p, q], res := some (r, .i 1) }
    | _, _, _ => none
  | .icmp _ _ .ptr _ _ => none
  | .cast r op src dst a =>
    match valOf L (a, src) with
    | some p =>
      match src, dst with
      | .i _, .i wb =>
        if op = "zext" then
          some { code := .zext, props := (⟨false⟩ : NnegProperties), args := [p], res := some (r, .i wb) }
        else if op = "trunc" then
          some { code := .trunc, props := (⟨false, false⟩ : NswNuwProperties), args := [p],
                 res := some (r, .i wb) }
        else none
      | .i wa, .ptr =>
        if op = "inttoptr" ∧ wa = 64 then
          some { code := .inttoptr, props := (), args := [p], res := some (r, .ptr) } else none
      | .ptr, .i wb =>
        if op = "ptrtoint" ∧ wb = 64 then
          some { code := .ptrtoint, props := (), args := [p], res := some (r, .i wb) } else none
      | .ptr, .ptr => none
    | none => none
  | .gep r b off =>
    match valOf L (b, .ptr) with
    | some p =>
      if -2147483648 < off ∧ off < 2147483648 then
        some { code := .getelementptr, props := gepProps off, args := [p], res := some (r, .ptr) }
      else none
    | none => none
  | .gepDyn r b i =>
    match valOf L (b, .ptr), valOf L (i, .i 64) with
    | some p, some q =>
      some { code := .getelementptr, props := gepProps (-2147483648), args := [p, q], res := some (r, .ptr) }
    | _, _ => none
  | .load r ty p =>
    match valOf L (p, .ptr) with
    | some p => some { code := .load, props := loadProps, args := [p], res := some (r, ty) }
    | none => none
  | .store v ty p =>
    match valOf L (v, ty), valOf L (p, .ptr) with
    | some v, some p => some { code := .store, props := storeProps, args := [v, p] }
    | _, _ => none
  | .call r rty f args =>
    match args.mapM (valOf L), refOf f with
    | some ps, some ref =>
      some { code := .call, props := (⟨some ref, .empty⟩ : LLVMCallProperties), args := ps,
             res := some (r, rty) }
    | _, _ => none
  | .callInd r rty fp args =>
    match valOf L (fp, .ptr), args.mapM (valOf L) with
    | some p, some ps =>
      some { code := .call, props := (⟨none, .empty⟩ : LLVMCallProperties), args := p :: ps,
             res := some (r, rty) }
    | _, _ => none
  | .addressof r s =>
    match refOf s with
    | some ref =>
      some { code := .mlir__addressof, props := (⟨ref, .empty⟩ : LLVMAddressOfProperties), args := [],
             res := some (r, .ptr) }
    | none => none
  | .alloca r n =>
    match valOf L (n, .i 64) with
    | some p =>
      some { code := .alloca, args := [p], res := some (r, .ptr),
             props := (⟨⟨0, IntegerType.signless 64⟩, Tm (.i 8), false⟩ : AllocaProperties) }
    | none => none
  | .memcpy d s n =>
    match valOf L (d, .ptr), valOf L (s, .ptr), valOf L (n, .i 64) with
    | some d, some s, some n =>
      some { code := .intr__memcpy, args := [d, s, n],
             props := (⟨false, none, none, none, none, none, none⟩ : LLVMMemIntrinsicProperties) }
    | _, _, _ => none

/-- The case values of a switch, as the emitter prints them; `parsedCaseValues` is what VeIR reads from them. -/
def switchProps (w : Nat) (cs : List (Nat × String)) : LLVMSwitchProperties :=
  { case_values := some (match cs with
      | [] => ⟨"", s!"tensor<0xi{w}>"⟩
      | [(k, _)] => ⟨toString (signedOf w k), s!"vector<1xi{w}>"⟩
      | cs => ⟨s!"[{plist (cs.map fun p => toString (signedOf w p.1))}]", s!"vector<{cs.length}xi{w}>"⟩)
    case_operand_segments := arr32 (cs.map fun _ => 0)
    branch_weights := none
    operandSegmentSizes := arr32 [1, 0, 0]
    parsedCaseValues := some ⟨w, (cs.map (·.1)).toArray⟩ }

/-- The VeIR operation of a terminator. -/
def termD (L : Names) (P : Labels) : MTerm → Option OpD
  | .ret v =>
    match valOf L v with
    | some p => some { code := .return, props := (), args := [p] }
    | none => none
  | .br l args =>
    match args.mapM (valOf L), blkOf P l (args.map (·.2)) with
    | some ps, some β =>
      some { code := .br, props := (⟨none⟩ : LLVMBrProperties), args := ps, succs := [β] }
    | _, _ => none
  | .condBr c t [] f [] =>
    match valOf L (c, .i 1), blkOf P t [], blkOf P f [] with
    | some p, some βt, some βf =>
      some { code := .cond_br, args := [p], succs := [βt, βf],
             props := (⟨arr32 [], none, arr32 [1, 0, 0]⟩ : LLVMCondBrProperties) }
    | _, _, _ => none
  | .condBr _ _ (_ :: _) _ _ => none
  | .condBr _ _ [] _ (_ :: _) => none
  | .switch v (.i w) d cs =>
    match valOf L (v, .i w), blkOf P d [], cs.mapM fun q => blkOf P q.2 [] with
    | some p, some βd, some βs =>
      if cs.all fun q => decide (q.1 < 2 ^ w) then
        some { code := .switch, props := switchProps w cs, args := [p], succs := βd :: βs }
      else none
    | _, _, _ => none
  | .switch _ .ptr _ _ => none
  | .unreachable => some { code := .unreachable, props := (), args := [] }

/-- Create the operation `d` with the regions `rs` at the end of the block `β`. -/
def emit (c : WfIRContext OpCode) (β : BlockPtr) (d : OpD) (rs : List RegionPtr := []) :
    Option (WfIRContext OpCode × OperationPtr) :=
  if h1 : ∀ v, v ∈ d.args.toArray → v.InBounds c.raw then
    if h2 : ∀ b, b ∈ d.succs.toArray → b.InBounds c.raw then
      if h3 : ∀ r, r ∈ rs.toArray → r.InBounds c.raw then
        if h4 : β.InBounds c.raw then
          WfRewriter.createOp c (OpCode.llvm d.code) (d.res.toList.map fun q => Tm q.2).toArray d.args.toArray
            d.succs.toArray rs.toArray d.props (some (.atEnd β)) h1 h2 h3 (by simpa [Option.maybe] using h4)
        else none
      else none
    else none
  else none

/-- Bind a new name. -/
def bind (L : Names) (r : String) (p : ValuePtr) (t : MTy) : Option Names :=
  match L.lookup r with
  | some _ => none
  | none => some ((r, p, t) :: L)

/-- Bind the result of a created operation. -/
def bindRes (L : Names) (o : OperationPtr) : Option (String × MTy) → Option Names
  | some (r, t) => bind L r (.opResult (o.getResult 0)) t
  | none => some L

/-- The operations of a block, then its terminator. -/
def buildOps (β : BlockPtr) (P : Labels) (t : MTerm) :
    List MOp → WfIRContext OpCode → Names → Option (WfIRContext OpCode × Names)
  | [], c, L =>
    match termD L P t with
    | some d =>
      match emit c β d with
      | some (c', _) => some (c', L)
      | none => none
    | none => none
  | o :: os, c, L =>
    match opD L o with
    | some d =>
      match emit c β d with
      | some (c', p) =>
        match bindRes L p d.res with
        | some L' => buildOps β P t os c' L'
        | none => none
      | none => none
    | none => none

/-- Bind the arguments of a block, from position `i`. -/
def bindArgs (β : BlockPtr) : Nat → List MArg → Names → Option Names
  | _, [], L => some L
  | i, (a, t) :: as, L =>
    match bind L a (.blockArgument (β.getArgument i)) t with
    | some L' => bindArgs β (i + 1) as L'
    | none => none

/-- Create the blocks of a function with their arguments, at the end of the region. -/
def buildBlocks (rg : RegionPtr) :
    List MBlock → WfIRContext OpCode → Names → Labels → Option (WfIRContext OpCode × Names × Labels)
  | [], c, L, P => some (c, L, P)
  | b :: bs, c, L, P =>
    if h : rg.InBounds c.raw then
      match P.lookup b.label with
      | some _ => none
      | none =>
        match WfRewriter.createBlock c (b.args.map fun a => Tm a.2).toArray (some (.atEnd rg))
            (by simpa [Option.maybe, BlockInsertPoint.InBounds] using h) with
        | some (c', β) =>
          match bindArgs β 0 b.args L with
          | some L' => buildBlocks rg bs c' L' ((b.label, β, b.args.map (·.2)) :: P)
          | none => none
        | none => none
    else none

/-- The operations of all blocks. -/
def fillBlocks (P : Labels) : List MBlock → WfIRContext OpCode → Names → Option (WfIRContext OpCode × Names)
  | [], c, L => some (c, L)
  | b :: bs, c, L =>
    match P.lookup b.label with
    | some (β, _) =>
      match buildOps β P b.term b.ops.toList c L with
      | some (c', L') => fillBlocks P bs c' L'
      | none => none
    | none => none

/-- The `llvm.func` operation. -/
def funcD (fn : MFunc) : OpD where
  code := .func
  props := ({ sym_name := ⟨fn.name.toUTF8⟩
              function_type := { inputs := (fn.params.map fun t => (Tm t).val).toArray, outputs := #[(Tm fn.ret).val] }
              extra := ⟨#[("linkage".toUTF8, .linkageAttr ⟨"external"⟩)]⟩ } : LLVMFuncProperties)
  args := []

/-- The arguments of the entry block have the types of the parameters. -/
def entryOK (fn : MFunc) : Bool :=
  match fn.blocks with
  | [] => true
  | b :: _ => decide (b.args.map (·.2) = fn.params)

/-- One function, at the end of the module's block `mb`. -/
def buildFunc (mb : BlockPtr) (fn : MFunc) (c : WfIRContext OpCode) :
    Option (WfIRContext OpCode × OperationPtr) :=
  if entryOK fn then
    match WfRewriter.createRegion c with
    | some (c1, rg) =>
      match buildBlocks rg fn.blocks c1 [] [] with
      | some (c2, L, P) =>
        match fillBlocks P fn.blocks c2 L with
        | some (c3, _) => emit c3 mb (funcD fn) [rg]
        | none => none
      | none => none
    | none => none
  else none

/-- All functions; the result lists the ones with a body. -/
def buildFuncs (mb : BlockPtr) :
    List MFunc → WfIRContext OpCode → Option (WfIRContext OpCode × List (String × OperationPtr))
  | [], c => some (c, [])
  | fn :: fns, c =>
    match buildFunc mb fn c with
    | some (c', o) =>
      match buildFuncs mb fns c' with
      | some (c'', fs) => some (c'', if fn.blocks.isEmpty then fs else (fn.name, o) :: fs)
      | none => none
    | none => none

/-- The function operations of a context. -/
abbrev FnOp (c : WfIRContext OpCode) :=
  {o : OperationPtr // o.InBounds c.raw ∧ (FunctionOp.of? o c.raw).isSome}

/-- The built module: the context, the `builtin.module`, and the functions with a body. -/
structure Built where
  ctx : WfIRContext OpCode
  mop : OperationPtr
  fs : List (String × FnOp ctx)

/-- A function operation with the evidence that it is one. -/
def asFn (c : WfIRContext OpCode) (q : String × OperationPtr) : Option (String × FnOp c) :=
  if h : q.2.InBounds c.raw ∧ (FunctionOp.of? q.2 c.raw).isSome then some (q.1, ⟨q.2, h⟩) else none

/-- **VeIR's module for the emitted module.** The names of the functions must differ. -/
def buildModule (m : MModule) : Option Built :=
  if (m.funcs.map (·.name)).Nodup then
    match WfIRContext.create OpCode with
    | some (c, mop) =>
      match (mop.getRegion! c.raw 0).getFirstBlock! c.raw with
      | some mb =>
        match buildFuncs mb m.funcs c with
        | some (c', fs) =>
          match fs.mapM (asFn c') with
          | some fs' => some ⟨c', mop, fs'⟩
          | none => none
        | none => none
      | none => none
    | none => none
  else none

/-- The functions of the built module by symbol. -/
def Built.functions (b : Built) : Std.HashMap ByteArray (FnOp b.ctx) :=
  Std.HashMap.ofList (b.fs.map fun q => (sym q.1, q.2))

end Middle.RouteRR.RcM
