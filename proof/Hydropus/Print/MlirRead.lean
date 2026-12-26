import Hydropus.Print.LlvmRead

/-!
# A reader of the MLIR text that `MModule.print` prints

`MModule.print` gives the text of the main theorem, in MLIR's generic syntax. `readMlir` reads exactly its lines, one
clause for each line form, and `readMlir_print` (`Hydropus/Print/MlirProof.lean`) says: for a module `m` with
`printableB m`,

    readMlir m.print = some (signedConsts m)

With this theorem the printer is not trusted. **What stays trusted is that this reader and the reader of the tool that
gets the text (VeIR, `mlir-translate`) agree** on these lines. `t` is `iN` or `!llvm.ptr`.

| line | read as |
|---|---|
| `"builtin.module"() ({` … `}) : () -> ()` | the module |
| `"llvm.func"() <{function_type = !llvm.func<t (t, …)>, linkage = #llvm.linkage<external>, sym_name = "f"}> ({` … `}) : () -> ()` | a function with its blocks |
| `  ^l(%x: t, …):` | the start of a block with its arguments |
| `    %r = "llvm.mlir.constant"() <{value = N : t}> : () -> t` | `MOp.const` |
| `    %r = "llvm.op"(%a, %b) : (t, t) -> t` | `MOp.binop` for `add sub mul udiv urem and or xor shl lshr intr.umulh` |
| `    %r = "llvm.icmp"(%a, %b) <{predicate = N : i64}> : (t, t) -> i1` | `MOp.icmp` |
| `    %r = "llvm.cast"(%a) : (t) -> t` | `MOp.cast` for `zext trunc inttoptr ptrtoint` |
| `    %r = "llvm.getelementptr"(%b) <{elem_type = i8, rawConstantIndices = array<i32: N>}> : …` | `MOp.gep` |
| `    %r = "llvm.getelementptr"(%b, %i) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>}> : …` | `MOp.gepDyn` |
| `    %r = "llvm.load"(%p) <{alignment = 1 : i64}> : (!llvm.ptr) -> t` | `MOp.load` |
| `    "llvm.store"(%v, %p) <{alignment = 1 : i64}> : (t, !llvm.ptr) -> ()` | `MOp.store` |
| `    %r = "llvm.call"(%x, …) <{callee = @"f"}> : (t, …) -> t` | `MOp.call` |
| `    %r = "llvm.call"(%f, %x, …) : (!llvm.ptr, t, …) -> t` | `MOp.callInd` |
| `    %r = "llvm.mlir.addressof"() <{global_name = @"s"}> : () -> !llvm.ptr` | `MOp.addressof` |
| `    %r = "llvm.alloca"(%n) <{elem_type = i8}> : (i64) -> !llvm.ptr` | `MOp.alloca` |
| `    "llvm.intr.memcpy"(%d, %s, %n) <{isVolatile = false}> : …` | `MOp.memcpy` |
| `    "llvm.return"(%v) : (t) -> ()` | `MTerm.ret` |
| `    "llvm.br"(%x, …) [^d] : (t, …) -> ()` | `MTerm.br` |
| `    "llvm.cond_br"(%c, %x, …, %y, …) [^t, ^f] <{operandSegmentSizes = array<i32: 1, n, m>}> : (i1, …) -> ()` | `MTerm.condBr`, `n` and `m` arguments |
| `    "llvm.switch"(%v) [^d, ^l, …] <{case_operand_segments = …, case_values = …, operandSegmentSizes = …}> : (t) -> ()` | `MTerm.switch`; a case value `N` is taken modulo `2^width` |
| `    "llvm.unreachable"() : () -> ()` | `MTerm.unreachable` |
-/

namespace Hydropus.Print

open PureVeir.Compiler

namespace Mlir

/-- `!llvm.ptr` or `iN`. -/
def mty : P MTy := fun s =>
  match lit "!llvm.ptr" s with
  | some s => some (.ptr, s)
  | none => do
    let s ← lit "i" s
    let (w, s) ← nat s
    return (.i w, s)

/-- `^l`. -/
def caret : P String := fun s => do
  let s ← lit "^" s
  name s

/-- `%x: t`. -/
def blockArg : P MArg := fun s => do
  let (v, s) ← val s
  let s ← lit ": " s
  let (t, s) ← mty s
  return ((v, t), s)

/-- `%x, …)`. -/
def operands : P (List String) := fun s => sepList val ", " ")" s s

/-- `t, …)`. -/
def types : P (List MTy) := fun s => sepList mty ", " ")" s s

/-- `(t, …) -> t'` after the opening parenthesis: the operand types and the result type. -/
def signature : P (List MTy × MTy) := fun s => do
  let (ts, s) ← types s
  let s ← lit " -> " s
  let (r, s) ← mty s
  return ((ts, r), s)

/-- The operands with their types, when there are as many of the one as of the other. -/
def typed (xs : List String) (ts : List MTy) : Option (List MArg) :=
  if xs.length = ts.length then some (xs.zip ts) else none

/-! ## The operations, after `"llvm.` -/

/-- `"(%a, %b) : (t, t) -> t`. -/
def binRest (r w : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (xs, s) ← operands s
  let s ← lit " : (" s
  let ((ts, t'), s) ← signature s
  match xs, ts with
  | [a, b], [t, t₁] => if t₁ = t ∧ t' = t then return (.binop r w t a b, s) else none
  | _, _ => none

/-- `"(%a) : (t) -> t'`. -/
def castRest (r w : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (a, s) ← val s
  let s ← lit ") : (" s
  let (t, s) ← mty s
  let s ← lit ") -> " s
  let (d, s) ← mty s
  return (.cast r w t d a, s)

def constRest (r : String) : P MOp := fun s => do
  let s ← lit "() <{value = " s
  let (v, s) ← int s
  let s ← lit " : " s
  let (t, s) ← mty s
  let s ← lit "}> : () -> " s
  let (t', s) ← mty s
  if t' = t then return (.const r t v, s) else none

def icmpRest (r : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (a, s) ← val s
  let s ← lit ", " s
  let (b, s) ← val s
  let s ← lit ") <{predicate = " s
  let (p, s) ← nat s
  let s ← lit " : i64}> : (" s
  let (t, s) ← mty s
  let s ← lit ", " s
  let (t', s) ← mty s
  let s ← lit ") -> i1" s
  if t' = t then return (.icmp r p t a b, s) else none

/-- A constant offset has one operand, a dynamic one two. -/
def gepRest (r : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (xs, s) ← operands s
  let s ← lit " <{elem_type = i8, rawConstantIndices = array<i32: " s
  let (off, s) ← int s
  match xs with
  | [b] => do
    let s ← lit ">}> : (!llvm.ptr) -> !llvm.ptr" s
    return (.gep r b off, s)
  | [b, i] => do
    let s ← lit ">}> : (!llvm.ptr, i64) -> !llvm.ptr" s
    if off = -2147483648 then return (.gepDyn r b i, s) else none
  | _ => none

def loadRest (r : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (p, s) ← val s
  let s ← lit ") <{alignment = 1 : i64}> : (!llvm.ptr) -> " s
  let (t, s) ← mty s
  return (.load r t p, s)

/-- A direct call has `callee`; an indirect one has the function pointer as its first operand. -/
def callRest (r : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (xs, s) ← operands s
  match lit " <{callee = @\"" s with
  | some s => do
    let (f, s) ← name s
    let s ← lit "\"}> : (" s
    let ((ts, t), s) ← signature s
    let args ← typed xs ts
    return (.call r t f args, s)
  | none => do
    let s ← lit " : (" s
    let ((ts, t), s) ← signature s
    match xs, ts with
    | f :: xs, .ptr :: ts => do
      let args ← typed xs ts
      return (.callInd r t f args, s)
    | _, _ => none

def addressofRest (r : String) : P MOp := fun s => do
  let s ← lit "() <{global_name = @\"" s
  let (g, s) ← name s
  let s ← lit "\"}> : () -> !llvm.ptr" s
  return (.addressof r g, s)

def allocaRest (r : String) : P MOp := fun s => do
  let s ← lit "(" s
  let (n, s) ← val s
  let s ← lit ") <{elem_type = i8}> : (i64) -> !llvm.ptr" s
  return (.alloca r n, s)

/-- What follows `%r = "llvm.w"`, by the word `w`. -/
def defRest (r w : String) : P MOp :=
  if w = "mlir.constant" then constRest r
  else if w = "icmp" then icmpRest r
  else if w = "getelementptr" then gepRest r
  else if w = "load" then loadRest r
  else if w = "call" then callRest r
  else if w = "mlir.addressof" then addressofRest r
  else if w = "alloca" then allocaRest r
  else if binops.contains w || w = "intr.umulh" then binRest r w
  else if casts.contains w then castRest r w
  else fun _ => none

def storeRest : P MOp := fun s => do
  let (v, s) ← val s
  let s ← lit ", " s
  let (p, s) ← val s
  let s ← lit ") <{alignment = 1 : i64}> : (" s
  let (t, s) ← mty s
  let s ← lit ", !llvm.ptr) -> ()" s
  return (.store v t p, s)

def memcpyRest : P MOp := fun s => do
  let (d, s) ← val s
  let s ← lit ", " s
  let (a, s) ← val s
  let s ← lit ", " s
  let (n, s) ← val s
  let s ← lit ") <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()" s
  return (.memcpy d a n, s)

/-- What follows the four spaces of a line of an operation. -/
def opBody : P MOp := fun s =>
  match lit "\"llvm.store\"(" s with
  | some s => storeRest s
  | none =>
    match lit "\"llvm.intr.memcpy\"(" s with
    | some s => memcpyRest s
    | none => do
      let (r, s) ← val s
      let s ← lit " = \"llvm." s
      let (w, s) ← name s
      let s ← lit "\"" s
      defRest r w s

def opLine : P MOp := fun s => do
  let s ← lit "    " s
  let (x, s) ← opBody s
  let s ← lit "\n" s
  return (x, s)

/-! ## Terminators -/

/-- `array<i32>`, or `array<i32: 0, …>` with one `0` for each case: the number of cases. -/
def segments : P Nat := fun s =>
  match lit "array<i32>" s with
  | some s => some (0, s)
  | none => do
    let s ← lit "array<i32: " s
    let (zs, s) ← sepList (fun s => (lit "0" s).map ((), ·)) ", " ">" s s
    if zs.isEmpty then none else return (zs.length, s)

/-- The case values and their type: `dense<> : tensor<0xt>`, `dense<N> : vector<1xt>` or
`dense<[N, …]> : vector<nxt>` with `n ≥ 2`. -/
def caseValues : P (List Int × MTy) := fun s => do
  let s ← lit "dense<" s
  match lit "> : tensor<0x" s with
  | some s => do
    let (t, s) ← mty s
    let s ← lit ">" s
    return (([], t), s)
  | none =>
    match lit "[" s with
    | some s => do
      let (vs, s) ← sepList int ", " "]" s s
      let s ← lit "> : vector<" s
      let (n, s) ← nat s
      let s ← lit "x" s
      let (t, s) ← mty s
      let s ← lit ">" s
      if n = vs.length ∧ 2 ≤ n then return ((vs, t), s) else none
    | none => do
      let (v, s) ← int s
      let s ← lit "> : vector<1x" s
      let (t, s) ← mty s
      let s ← lit ">" s
      return (([v], t), s)

/-- The case value `N`, which is in the signed range of `t`, and its label. -/
def caseOf (t : MTy) (c : Int × String) : Option (Nat × String) :=
  if signedOf (widthOf t) c.1 = c.1 then some ((c.1 % 2 ^ widthOf t).toNat, c.2) else none

def switchRest : P MTerm := fun s => do
  let (v, s) ← val s
  let s ← lit ") [" s
  let (ls, s) ← sepList caret ", " "]" s s
  let s ← lit " <{case_operand_segments = " s
  let (n, s) ← segments s
  let s ← lit ", case_values = " s
  let ((vs, t), s) ← caseValues s
  let s ← lit ", operandSegmentSizes = array<i32: 1, 0, 0>}> : (" s
  let (t', s) ← mty s
  let s ← lit ") -> ()" s
  match ls with
  | d :: ls => do
    let cases ← (vs.zip ls).mapM (caseOf t)
    if t' = t ∧ n = ls.length ∧ vs.length = ls.length then return (.switch v t d cases, s) else none
  | [] => none

def brRest : P MTerm := fun s => do
  let (xs, s) ← operands s
  let s ← lit " [^" s
  let (d, s) ← name s
  let s ← lit "] : (" s
  let (ts, s) ← types s
  let s ← lit " -> ()" s
  let args ← typed xs ts
  return (.br d args, s)

def condBrRest : P MTerm := fun s => do
  let (xs, s) ← operands s
  let s ← lit " [^" s
  let (t, s) ← name s
  let s ← lit ", ^" s
  let (f, s) ← name s
  let s ← lit "] <{operandSegmentSizes = array<i32: 1, " s
  let (n, s) ← nat s
  let s ← lit ", " s
  let (m, s) ← nat s
  let s ← lit ">}> : (" s
  let (ts, s) ← types s
  let s ← lit " -> ()" s
  match xs, ts with
  | c :: xs, .i 1 :: ts => do
    let args ← typed xs ts
    if args.length = n + m then return (.condBr c t (args.take n) f (args.drop n), s) else none
  | _, _ => none

def retRest : P MTerm := fun s => do
  let (v, s) ← val s
  let s ← lit ") : (" s
  let (t, s) ← mty s
  let s ← lit ") -> ()" s
  return (.ret (v, t), s)

/-- What follows the four spaces of the last line of a block. -/
def termBody : P MTerm := fun s =>
  match lit "\"llvm.return\"(" s with
  | some s => retRest s
  | none =>
  match lit "\"llvm.br\"(" s with
  | some s => brRest s
  | none =>
  match lit "\"llvm.cond_br\"(" s with
  | some s => condBrRest s
  | none =>
  match lit "\"llvm.switch\"(" s with
  | some s => switchRest s
  | none => do
    let s ← lit "\"llvm.unreachable\"() : () -> ()" s
    return (.unreachable, s)

def termLine : P MTerm := fun s => do
  let s ← lit "    " s
  let (x, s) ← termBody s
  let s ← lit "\n" s
  return (x, s)

/-! ## Blocks, functions, the module -/

def block : P MBlock := fun s => do
  let s ← lit "  ^" s
  let (l, s) ← name s
  let s ← lit "(" s
  let (args, s) ← sepList blockArg ", " ")" s s
  let s ← lit ":\n" s
  let (ops, s) ← many opLine s s
  let (t, s) ← termLine s
  return ({ label := l, args, ops := ops.toArray, term := t }, s)

/-- The end of a region. -/
def close : String := "}) : () -> ()\n"

def func : P MFunc := fun s => do
  let s ← lit "\"llvm.func\"() <{function_type = !llvm.func<" s
  let (r, s) ← mty s
  let s ← lit " (" s
  let (params, s) ← types s
  let s ← lit ">, linkage = #llvm.linkage<external>, sym_name = \"" s
  let (n, s) ← name s
  let s ← lit "\"}> ({\n" s
  let (blocks, s) ← many block s s
  let s ← lit close s
  return ({ name := n, params, ret := r, blocks }, s)

end Mlir

/-- The reader of the MLIR text. -/
def readMlir (text : String) : Option MModule := do
  let s ← lit "\"builtin.module\"() ({\n" text.toList
  let (funcs, s) ← many Mlir.func s s
  let s ← lit Mlir.close s
  if s.isEmpty then return { funcs } else none

end Hydropus.Print
