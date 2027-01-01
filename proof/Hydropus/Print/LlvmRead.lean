import Hydropus.Print.Basic

/-!
# A reader of the LLVM IR that `llvmText` prints

`readLlvm` reads exactly the lines that `Hydropus.llvmText` writes, one clause for each line form. The theorem is in
`Hydropus/Print/LlvmModule.lean`: for a module `m` with `printableB m`,

    readLlvm (llvmText m) = some (signedConsts m)

With this theorem the printer is not trusted: what a text says is what this reader makes of it. **What stays trusted is
that this reader and LLVM's reader agree** on the following lines. `t` is `iN` or `ptr`, `%x` a value or a label, `@"f"`
a symbol, `N` a decimal number, possibly negative.

| line | read as |
|---|---|
| `declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)` | first line of every module; nothing |
| `declare t @"f"(t, …)` | a function without blocks |
| `define t @"f"(t %x, …) {` … `}` | a function; the first block is the entry, its arguments are the parameters. If `f` begins with `lean_`, `noinline` stands before `{` |
| `l:` | the start of the block `l` |
| `  %r = phi t [ %x, %p ], …` | a block argument `r : t`; on the branch from the block `p` it gets `x` |
| `  %r = add t 0, N` | `MOp.const r t N` |
| `  %r = op t %a, %b` | `MOp.binop` for `add sub mul udiv urem and or xor shl lshr` |
| `  %r = icmp pred t %a, %b` | `MOp.icmp`, `pred` among `eq ne slt sle sgt sge ult ule ugt uge` |
| `  %r = cast t %a to t` | `MOp.cast` for `zext trunc inttoptr ptrtoint` |
| `  %r = getelementptr i8, ptr %b, i64 N` | `MOp.gep` |
| `  %r = getelementptr i8, ptr %b, i64 %i` | `MOp.gepDyn` |
| `  %r = getelementptr i8, ptr @"s", i64 0` | `MOp.addressof` |
| `  %r = load t, ptr %p, align 1` | `MOp.load` |
| `  store t %v, ptr %p, align 1` | `MOp.store` |
| `  %r = call t @"f"(t %x, …)` | `MOp.call` |
| `  %r = call t %f(t %x, …)` | `MOp.callInd` |
| `  %r = alloca i8, i64 %n, align 16` | `MOp.alloca` |
| `  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 %n, i1 false)` | `MOp.memcpy` |
| five lines `zext`, `zext`, `mul`, `lshr … , N`, `trunc` with the names `%r.h.a` … | `MOp.binop r "intr.umulh"` |
| `  ret t %v` | `MTerm.ret` |
| `  br label %d` | `MTerm.br`; the arguments of the edge come from the `phi` lines of `d` |
| `  br i1 %c, label %t, label %f` | `MTerm.condBr` |
| `  switch t %v, label %d [ t N, label %l … ]` | `MTerm.switch`; a case value `N` is taken modulo `2^width` |
| `  unreachable` | `MTerm.unreachable` |

Three points of this agreement are not about reading, since the module does not record them: `load` and `store` say `align 1`, as the MLIR
text of the same module does, so LLVM assumes nothing about their addresses; `alloca` says `align 16`, which the MLIR text does not; and
`noinline`, which the MLIR text does not say either, only tells LLVM not to copy a function into its callers.

LLVM reads a symbol that begins with `llvm.` as one of its own functions, so `printableB` refuses such a name (`globOk`). The only one in a
text is that of the first line, for `MOp.memcpy`.
-/

namespace Hydropus.Print

open PureVeir.Compiler

/-! ## Words -/

/-- `ptr` or `iN`. -/
def ty : P MTy := fun s =>
  match lit "ptr" s with
  | some s => some (.ptr, s)
  | none => do
    let s ← lit "i" s
    let (w, s) ← nat s
    return (.i w, s)

/-- A value or a label: `%x`. -/
def val : P String := fun s => do
  let s ← lit "%" s
  name s

/-- A symbol: `@"f"`. -/
def glob : P String := fun s => do
  let s ← lit "@\"" s
  let (x, s) ← name s
  let s ← lit "\"" s
  return (x, s)

/-- A typed operand: `t %x`. -/
def arg : P MArg := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  let (v, s) ← val s
  return ((v, t), s)

/-- The number of bits of a type; a pointer has 64. -/
def widthOf : MTy → Nat
  | .i w => w
  | .ptr => 64

/-! ## The lines of an operation -/

/-- What one line of an operation says. `shr` is the shift by a constant, which occurs only in the five lines of
`intr.umulh`. -/
inductive Raw where
  | op (o : MOp)
  | shr (r : String) (ty : MTy) (a : String) (n : Nat)

def binops : List String := ["add", "sub", "mul", "udiv", "urem", "and", "or", "xor", "shl", "lshr"]

def casts : List String := ["zext", "trunc", "inttoptr", "ptrtoint"]

def predicates : List String := ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"]

/-- `t %a, %b`: a binary operation. -/
def binRest (r w : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  let (a, s) ← val s
  let s ← lit ", " s
  let (b, s) ← val s
  return (.op (.binop r w t a b), s)

/-- `add t 0, N` is a constant; `add t %a, %b` an addition. -/
def addRest (r : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  match lit "0, " s with
  | some s => do
    let (v, s) ← int s
    return (.op (.const r t v), s)
  | none => do
    let (a, s) ← val s
    let s ← lit ", " s
    let (b, s) ← val s
    return (.op (.binop r "add" t a b), s)

/-- `lshr t %a, %b`, or `lshr t %a, N` inside `intr.umulh`. -/
def lshrRest (r : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  let (a, s) ← val s
  let s ← lit ", " s
  match val s with
  | some (b, s) => return (.op (.binop r "lshr" t a b), s)
  | none => do
    let (n, s) ← nat s
    return (.shr r t a n, s)

/-- `icmp pred t %a, %b`. -/
def icmpRest (r : String) : P Raw := fun s => do
  let (p, s) ← name s
  let s ← lit " " s
  let (t, s) ← ty s
  let s ← lit " " s
  let (a, s) ← val s
  let s ← lit ", " s
  let (b, s) ← val s
  if predicates.contains p then return (.op (.icmp r (predicates.idxOf p) t a b), s) else none

/-- `cast t %a to t'`. -/
def castRest (r w : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  let (a, s) ← val s
  let s ← lit " to " s
  let (d, s) ← ty s
  return (.op (.cast r w t d a), s)

/-- `getelementptr i8, ptr …`: a constant offset, a dynamic offset, or the address of a symbol. -/
def gepRest (r : String) : P Raw := fun s => do
  let s ← lit "i8, ptr " s
  match glob s with
  | some (g, s) => do
    let s ← lit ", i64 0" s
    return (.op (.addressof r g), s)
  | none => do
    let (b, s) ← val s
    let s ← lit ", i64 " s
    match val s with
    | some (i, s) => return (.op (.gepDyn r b i), s)
    | none => do
      let (off, s) ← int s
      return (.op (.gep r b off), s)

/-- `load t, ptr %p, align 1`. -/
def loadRest (r : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit ", ptr " s
  let (p, s) ← val s
  let s ← lit ", align 1" s
  return (.op (.load r t p), s)

/-- `call t @"f"(args)` or `call t %f(args)`. -/
def callRest (r : String) : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  match glob s with
  | some (f, s) => do
    let s ← lit "(" s
    let (args, s) ← sepList arg ", " ")" s s
    return (.op (.call r t f args), s)
  | none => do
    let (f, s) ← val s
    let s ← lit "(" s
    let (args, s) ← sepList arg ", " ")" s s
    return (.op (.callInd r t f args), s)

/-- `alloca i8, i64 %n, align 16`. -/
def allocaRest (r : String) : P Raw := fun s => do
  let s ← lit "i8, i64 " s
  let (n, s) ← val s
  let s ← lit ", align 16" s
  return (.op (.alloca r n), s)

/-- What follows `%r = w `, by the word `w`. -/
def defRest (r w : String) : P Raw :=
  if w = "add" then addRest r
  else if w = "lshr" then lshrRest r
  else if w = "icmp" then icmpRest r
  else if w = "getelementptr" then gepRest r
  else if w = "load" then loadRest r
  else if w = "call" then callRest r
  else if w = "alloca" then allocaRest r
  else if binops.contains w then binRest r w
  else if casts.contains w then castRest r w
  else fun _ => none

/-- `store t %v, ptr %p, align 1`. -/
def storeRest : P Raw := fun s => do
  let (t, s) ← ty s
  let s ← lit " " s
  let (v, s) ← val s
  let s ← lit ", ptr " s
  let (p, s) ← val s
  let s ← lit ", align 1" s
  return (.op (.store v t p), s)

/-- `call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 %n, i1 false)`, after `(ptr `. -/
def memcpyRest : P Raw := fun s => do
  let (d, s) ← val s
  let s ← lit ", ptr " s
  let (a, s) ← val s
  let s ← lit ", i64 " s
  let (n, s) ← val s
  let s ← lit ", i1 false)" s
  return (.op (.memcpy d a n), s)

/-- What follows the two spaces of a line of an operation, without the end of the line. -/
def opBody : P Raw := fun s =>
  match lit "store " s with
  | some s => storeRest s
  | none =>
    match lit "call void @llvm.memcpy.p0.p0.i64(ptr " s with
    | some s => memcpyRest s
    | none => do
      let (r, s) ← val s
      let s ← lit " = " s
      let (w, s) ← name s
      let s ← lit " " s
      defRest r w s

/-- One line of an operation. -/
def opLine : P Raw := fun s => do
  let s ← lit "  " s
  let (x, s) ← opBody s
  let s ← lit "\n" s
  return (x, s)

/-- The five lines of `intr.umulh` are one operation; a shift by a constant occurs nowhere else. -/
def unfold : List Raw → Option (List MOp)
  | [] => some []
  | .op (.cast ra "zext" (.i w) (.i d) a) :: .op (.cast rb "zext" (.i w₁) (.i d₁) b) ::
      .op (.binop p "mul" (.i d₂) x y) :: .shr h (.i d₃) p' n :: .op (.cast r "trunc" (.i d₄) (.i w₂) h') :: rest =>
    if ra = r ++ ".h.a" ∧ rb = r ++ ".h.b" ∧ p = r ++ ".h.p" ∧ h = r ++ ".h.s" ∧ x = ra ∧ y = rb ∧ p' = p ∧ h' = h ∧
        d = 2 * w ∧ w₁ = w ∧ d₁ = d ∧ d₂ = d ∧ d₃ = d ∧ n = w ∧ d₄ = d ∧ w₂ = w then
      (unfold rest).map (MOp.binop r "intr.umulh" (.i w) a b :: ·)
    else none
  | .op o :: rest => (unfold rest).map (o :: ·)
  | .shr .. :: _ => none

/-! ## Phi lines and terminators -/

/-- `[ %x, %p ]`: the value and the predecessor. -/
def incoming : P (String × String) := fun s => do
  let s ← lit "[ " s
  let (x, s) ← val s
  let s ← lit ", " s
  let (p, s) ← val s
  let s ← lit " ]" s
  return ((x, p), s)

/-- A block argument with its incoming values. -/
abbrev Phi := String × MTy × List (String × String)

/-- `  %r = phi t [ %x, %p ], …`. -/
def phiLine : P Phi := fun s => do
  let s ← lit "  " s
  let (v, s) ← val s
  let s ← lit " = phi " s
  let (t, s) ← ty s
  let s ← lit " " s
  let (ins, s) ← sepList incoming ", " "\n" s s
  return ((v, t, ins), s)

/-- `t N, label %l`, a case of a `switch` on the type `t`. The value is in the signed range of `t`. -/
def caseItem (t : MTy) : P (Nat × String) := fun s => do
  let (t', s) ← ty s
  let s ← lit " " s
  let (k, s) ← int s
  let s ← lit ", label " s
  let (l, s) ← val s
  if t' = t ∧ signedOf (widthOf t) k = k then return (((k % 2 ^ widthOf t).toNat, l), s) else none

/-- What follows the two spaces of the last line of a block. The arguments of the edges are not on the line. -/
def termBody : P MTerm := fun s =>
  match lit "ret " s with
  | some s => do
    let (v, s) ← arg s
    return (.ret v, s)
  | none =>
  match lit "br label " s with
  | some s => do
    let (d, s) ← val s
    return (.br d [], s)
  | none =>
  match lit "br i1 " s with
  | some s => do
    let (c, s) ← val s
    let s ← lit ", label " s
    let (t, s) ← val s
    let s ← lit ", label " s
    let (f, s) ← val s
    return (.condBr c t [] f [], s)
  | none =>
  match lit "switch " s with
  | some s => do
    let (t, s) ← ty s
    let s ← lit " " s
    let (v, s) ← val s
    let s ← lit ", label " s
    let (d, s) ← val s
    let s ← lit " [ " s
    let (cases, s) ← sepList (caseItem t) " " " ]" s s
    return (.switch v t d cases, s)
  | none => do
    let s ← lit "unreachable" s
    return (.unreachable, s)

def termLine : P MTerm := fun s => do
  let s ← lit "  " s
  let (x, s) ← termBody s
  let s ← lit "\n" s
  return (x, s)

/-! ## Blocks and functions -/

/-- A block as it is written: the edges have no arguments yet. -/
structure RawBlock where
  label : String
  phis : List Phi
  ops : List MOp
  term : MTerm

/-- `l:`, the `phi` lines, the operations, the terminator. -/
def block : P RawBlock := fun s => do
  let (l, s) ← name s
  let s ← lit ":\n" s
  let (phis, s) ← many phiLine s s
  let (lines, s) ← many opLine s s
  let (t, s) ← termLine s
  let ops ← unfold lines
  return ({ label := l, phis, ops, term := t }, s)

/-- The arguments of the edge from the block `p` to the block `d`: of each `phi` of `d`, the value that comes from `p`. -/
def edgeArgs (bs : List RawBlock) (p d : String) : Option (List MArg) := do
  let tb ← bs.find? (·.label == d)
  tb.phis.mapM fun (_, t, ins) => do
    let (x, _) ← ins.find? (·.2 == p)
    return (x, t)

/-- The terminator of the block `p` with the arguments of its edges. -/
def fillTerm (bs : List RawBlock) (p : String) : MTerm → Option MTerm
  | .br d _ => do return .br d (← edgeArgs bs p d)
  | .condBr c t _ f _ => do return .condBr c t (← edgeArgs bs p t) f (← edgeArgs bs p f)
  | t => some t

def fillBlock (bs : List RawBlock) (args : List MArg) (b : RawBlock) : Option MBlock := do
  let t ← fillTerm bs b.label b.term
  return { label := b.label, args, ops := b.ops.toArray, term := t }

/-- The `phi` lines of `b` say what the branches of the function say, edge by edge. -/
def phisOk (es : List (String × String × List MArg)) (b : RawBlock) : Bool :=
  b.phis.zipIdx.all fun ((_, _, ins), k) =>
    ins == (es.filter (·.1 == b.label)).map fun e => ((e.2.2[k]?.map (·.1)).getD "", e.2.1)

/-- The blocks of a function with the parameters `params`: the entry block has no `phi`. -/
def assemble (params : List MArg) : List RawBlock → Option (List MBlock)
  | [] => none
  | entry :: others => do
    let bs := entry :: others
    let e ← fillBlock bs params entry
    let rest ← others.mapM fun b => fillBlock bs (b.phis.map fun (v, t, _) => (v, t)) b
    if entry.phis.isEmpty && others.all (phisOk (edges (e :: rest))) then return e :: rest else none

/-- `declare …`, or `define …` with its blocks. -/
def func : P MFunc := fun s =>
  match lit "declare " s with
  | some s => do
    let (r, s) ← ty s
    let s ← lit " " s
    let (n, s) ← glob s
    let s ← lit "(" s
    let (params, s) ← sepList ty ", " ")" s s
    let s ← lit "\n" s
    return ({ name := n, params, ret := r, blocks := [] }, s)
  | none => do
    let s ← lit "define " s
    let (r, s) ← ty s
    let s ← lit " " s
    let (n, s) ← glob s
    let s ← lit "(" s
    let (args, s) ← sepList arg ", " ")" s s
    let s ← lit (llAttr n) s
    let s ← lit " {\n" s
    let (raw, s) ← many block s s
    let s ← lit "}\n" s
    let blocks ← assemble args raw
    return ({ name := n, params := args.map (·.2), ret := r, blocks }, s)

/-- The first line of every module. -/
def header : String := "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n"

/-- The reader: the header, functions, and nothing after them. -/
def readLlvm (text : String) : Option MModule := do
  let s ← lit header text.toList
  let (funcs, s) ← many func s s
  if s.isEmpty then return { funcs } else none

/-! ## The condition on the module -/

/-- A value or a label that both readers take as it is: a symbol name that does not begin with a digit (LLVM reads `%3` as
the number of an unnamed value). -/
def valOk (s : String) : Bool := symOk s && !(s.toList.head?.any Char.isDigit)

/-- The name of a function or a symbol. LLVM reads a name that begins with `llvm.` as one of its intrinsics, whatever the module says. -/
def globOk (s : String) : Bool := symOk s && !("llvm.".toList.isPrefixOf s.toList)

theorem globOk_symOk {s : String} (h : globOk s = true) : symOk s = true := (Bool.and_eq_true_iff.1 h).1

def isInt : MTy → Bool
  | .i _ => true
  | .ptr => false

def opOk : MOp → Bool
  | .const r _ _ => valOk r
  | .binop r op t a b => valOk r && valOk a && valOk b && (binops.contains op || (op == "intr.umulh" && isInt t))
  | .icmp r p _ a b => valOk r && valOk a && valOk b && decide (p ≤ 9)
  | .cast r op _ _ a => valOk r && valOk a && casts.contains op
  -- the MLIR text holds the offset in an `i32`, whose least value marks a dynamic offset; LLVM truncates a constant that
  -- does not fit
  | .gep r b off => valOk r && valOk b && decide (-2 ^ 31 < off) && decide (off < 2 ^ 31)
  | .gepDyn r b i => valOk r && valOk b && valOk i
  | .load r _ p => valOk r && valOk p
  | .store v _ p => valOk v && valOk p
  | .call r _ f args => valOk r && globOk f && args.all (valOk ·.1)
  | .callInd r _ f args => valOk r && valOk f && args.all (valOk ·.1)
  | .addressof r s => valOk r && globOk s
  | .alloca r n => valOk r && valOk n
  | .memcpy d s n => valOk d && valOk s && valOk n

/-- The edge to `d` gives the arguments of `d`, with their types; no branch goes to the entry block. -/
def edgeOk (bs : List MBlock) (entry d : String) (args : List MArg) : Bool :=
  d != entry && (bs.find? (·.label == d)).any (fun tb => args.map (·.2) == tb.args.map (·.2)) && args.all (valOk ·.1)

def termOk (bs : List MBlock) (entry : String) : MTerm → Bool
  | .ret v => valOk v.1
  | .br d args => edgeOk bs entry d args
  -- with one target for both branches the `phi` cannot tell them apart
  | .condBr c t ta f fa => valOk c && edgeOk bs entry t ta && edgeOk bs entry f fa && (t != f || ta == fa)
  | .switch v t d cases => valOk v && isInt t && edgeOk bs entry d [] &&
      cases.all fun (k, l) => decide (k < 2 ^ widthOf t) && edgeOk bs entry l []
  | .unreachable => true

def blockOk (bs : List MBlock) (entry : String) (b : MBlock) : Bool :=
  valOk b.label && b.args.all (valOk ·.1) && b.ops.toList.all opOk && termOk bs entry b.term

def funcOk (f : MFunc) : Bool :=
  globOk f.name &&
    match f.blocks with
    | [] => true
    | entry :: _ =>
      f.params == entry.args.map (·.2) && decide (f.blocks.map (·.label)).Nodup && f.blocks.all (blockOk f.blocks entry.label)

/-- The condition under which the reader takes the text of `m` back. -/
def printableB (m : MModule) : Bool := m.funcs.all funcOk

/-! ## What the text does not keep -/

/-- A constant is printed as its value in the signed range of its type: the same bits. -/
def signedConst : MOp → MOp
  | .const r t v => .const r t (signedOf (widthOf t) v)
  | o => o

def signedBlock (b : MBlock) : MBlock := { b with ops := b.ops.map signedConst }

def signedConsts (m : MModule) : MModule := { funcs := m.funcs.map fun f => { f with blocks := f.blocks.map signedBlock } }

end Hydropus.Print
