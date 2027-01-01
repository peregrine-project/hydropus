import Lean

/-!
# The machine code of a function without its module

`native_code x : T := f from M` loads the module `M` into an environment of its own and copies the compiled code of `f`, and of all functions
that `f` reaches, into the present module. Lean's code generator then writes them into the C file of the present module, as if they were
defined here. `x : T` is `f` as machine code. A program that imports the present module is linked with this code, and neither with `M` nor
with the modules that `M` imports. This matters for the compiler of Hydropus: 500 of the 5000 modules behind it have functions that it runs,
and the others are proofs and Mathlib.

What is copied is the intermediate representation (IR) that Lean stored when it compiled each module, the same that its interpreter runs. So
`x` and `f` are the same code. The copy is a change of the data type only, from `Lean.IR.Decl` back to `LCNF.Decl .impure`, from which Lean
made it (`Lean.IR.toIR`); the generator of C takes the latter.

* A function of a module that is imported here (Lean itself, `Hydropus.Config`) is called and not copied.
* A constant is computed at its first use, as in the interpreter, and not when the program starts.
* A constant `d` that is made by `initialize` is not copied. The list after `with` has an entry `d := c`, where `c` is a constant of the same
  type of the present module or of one that it imports. Without an entry the command fails and names the constant.
-/

open Lean Compiler.LCNF

namespace Hydropus.NativeCopy

/-- The code of a function of an imported module, as Lean's interpreter looks it up (`Lean.IR.findInterpDecl`): a package of Lean's module
system stores it apart from the `.olean` file, which has a declaration without code. -/
def findCode (env : Environment) (n : Name) : Option IR.Decl := do
  let i ← env.getModuleIdxFor? n
  let find (ds : Array IR.Decl) := ds.binSearch (.extern n #[] default default) fun a b => Name.quickLt a.name b.name
  find (IR.declMapExt.getModuleIREntries env i) <|> find (IR.declMapExt.getModuleEntries env i)

/-! ## From the IR to the input of the code generator -/

def ty : IR.IRType → Lean.Expr
  | .float => ImpureType.float
  | .float32 => ImpureType.float32
  | .uint8 => ImpureType.uint8
  | .uint16 => ImpureType.uint16
  | .uint32 => ImpureType.uint32
  | .uint64 => ImpureType.uint64
  | .usize => ImpureType.usize
  | .erased => ImpureType.erased
  | .object => ImpureType.object
  | .tobject => ImpureType.tobject
  | .tagged => ImpureType.tagged
  | .void => ImpureType.void
  -- Lean 4.37 makes no code with these two
  | .struct .. => ImpureType.object
  | .union .. => ImpureType.object

def var (x : IR.VarId) : FVarId := ⟨.num `x x.idx⟩
def joinPoint (j : IR.JoinPointId) : FVarId := ⟨.num `j j.idx⟩

def arg : IR.Arg → Arg .impure
  | .var x => .fvar (var x)
  | .erased => .erased

def param (p : IR.Param) : Param .impure :=
  { fvarId := var p.x, binderName := .num `x p.x.idx, type := ty p.ty, borrow := p.borrow }

def ctor (i : IR.CtorInfo) : CtorInfo := ⟨i.name, i.cidx, i.size, i.usize, i.ssize⟩

def lit (t : IR.IRType) : IR.LitVal → LitValue
  | .str s => .str s
  | .num n => match t with
    | .uint8 => .uint8 n.toUInt8
    | .uint16 => .uint16 n.toUInt16
    | .uint32 => .uint32 n.toUInt32
    | .uint64 => .uint64 n.toUInt64
    | .usize => .usize n.toUInt64
    | _ => .nat n

/-- `ρ` replaces the constants made by `initialize`. -/
def value (ρ : NameMap Name) (t : IR.IRType) : IR.Expr → LetValue .impure
  | .ctor i ys => .ctor (ctor i) (ys.map arg)
  | .reset n x => .reset n (var x)
  | .reuse x i u ys => .reuse (var x) (ctor i) u (ys.map arg)
  | .proj i x => .oproj i (var x)
  | .uproj i x => .uproj i (var x)
  | .sproj n o x => .sproj n o (var x)
  | .fap c ys => .fap ((ρ.find? c).getD c) (ys.map arg)
  | .pap c ys => .pap c (ys.map arg)
  | .ap x ys => .fvar (var x) (ys.map arg)
  | .box t x => .box (ty t) (var x)
  | .unbox x => .unbox (var x)
  | .lit v => .lit (lit t v)
  | .isShared x => .isShared (var x)

partial def code (ρ : NameMap Name) : IR.FnBody → Code .impure
  | .vdecl x t e b => .let { fvarId := var x, binderName := .num `x x.idx, type := ty t, value := value ρ t e } (code ρ b)
  | .jdecl j xs v b => .jp (.mk (joinPoint j) (.num `j j.idx) (xs.map param) ImpureType.tobject (code ρ v)) (code ρ b)
  | .set x i y b => .oset (var x) i (arg y) (code ρ b)
  | .setTag x i b => .setTag (var x) i (code ρ b)
  | .uset x i y b => .uset (var x) i (var y) (code ρ b)
  | .sset x i o y t b => .sset (var x) i o (var y) (ty t) (code ρ b)
  | .inc x n c p b => .inc (var x) n c p (code ρ b)
  | .dec x n c p b => .dec (var x) n c p none (code ρ b)
  | .del x b => .del (var x) (code ρ b)
  | .case t x _ alts => .cases (.mk t ImpureType.tobject (var x) (alts.map fun
      | .ctor i b => .ctorAlt (ctor i) (code ρ b)
      | .default b => .default (code ρ b)))
  | .ret (.var x) => .return (var x)
  | .ret .erased =>
    let r : FVarId := ⟨`r⟩
    .let { fvarId := r, binderName := .num `r 0, type := ImpureType.erased, value := .erased } (.return r)
  | .jmp j ys => .jmp (joinPoint j) (ys.map arg)
  | .unreachable => .unreach ImpureType.tobject

def decl (ρ : NameMap Name) (d : IR.Decl) : Decl .impure :=
  { name := d.name, levelParams := [], type := ty d.resultType, params := d.params.map param, recursive := false
    inlineAttr? := none
    value := match d with
      | .fdecl (body := b) .. => .code (code ρ b)
      | .extern (ext := e) .. => .extern e }

/-! ## The functions that are copied -/

/-- The functions that a piece of code calls. -/
partial def calls (b : IR.FnBody) (r : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ (.fap f _) k | .vdecl _ _ (.pap f _) k => calls k (r.push f)
  | .jdecl _ _ v k => calls k (calls v r)
  | .case _ _ _ alts => alts.foldl (fun r a => calls a.body r) r
  | b => if b.isTerminal then r else calls b.body r

structure State where
  seen : NameSet := {}
  functions : Array IR.Decl := #[]
  failures : Array String := #[]

/-- Collects `n` and what it reaches in `src`, except what the environment `here` has already, and the constants of `ρ`. -/
partial def visit (here src : Environment) (ρ : NameMap Name) (n : Name) : StateM State Unit := do
  if (← get).seen.contains n || ρ.contains n || (here.getModuleIdxFor? n).isSome || here.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let fail (m : String) : StateM State Unit := modify fun s => { s with failures := s.failures.push s!"{n}: {m}" }
  if isIOUnitInitFn src n || hasInitAttr src n then return ← fail "made by `initialize`; give a constant for it after `with`"
  let some d := findCode src n | fail "no code"
  match d with
  | .fdecl (body := b) .. => for f in calls b #[] do visit here src ρ f
  | .extern (ext := e) .. => match getExternEntryFor e `c with
    | some (.standard ..) | some (.inline ..) => pure ()
    | _ => fail "a function without code"
  modify fun s => { s with functions := s.functions.push d }

/-- Adds the code of a function to the present module. -/
def add (ρ : NameMap Name) (d : IR.Decl) : CoreM Unit := do
  let n := d.name
  (decl ρ d).saveImpure
  modifyEnv (recordFinalImpureDecl · n)
  if let .extern (ext := e) .. := d then
    setEnv <| ← ofExcept <| externAttr.setParam (← getEnv) n e
  else if d.params.isEmpty && d.resultType != .erased then
    -- the generator computes the constants of this list at their first use
    modifyEnv (cacheClosedTermName · (mkConst n) n)

/-- `d` with the name `n` and the signature `s`, which can differ from that of `d` in the parameters that are borrowed: a parameter that only
`s` borrows gets a reference for `d`, and one that only `d` borrows is released after the call. -/
def adapt (d : IR.Decl) (n : Name) (s : Signature .impure) : CoreM IR.Decl := do
  unless s.type == ty d.resultType && s.params.map (·.type) == d.params.map (ty ·.ty) do
    throwError "native_code: `{d.name}` has another type as code"
  let ps := d.params.zip (s.params.map (·.borrow))
  let r : IR.VarId := ⟨(d.params.foldl (fun k p => max k p.x.idx) 0) + 1⟩
  let after := ps.foldl (init := IR.FnBody.ret (.var r)) fun b (p, borrow) =>
    if p.borrow && !borrow && !p.ty.isScalar then .dec p.x 1 true false b else b
  let call := IR.FnBody.vdecl r d.resultType (.fap d.name (d.params.map (.var ·.x))) after
  let body := ps.foldl (init := call) fun b (p, borrow) =>
    if borrow && !p.borrow && !p.ty.isScalar then .inc p.x 1 true false b else b
  return .fdecl n (ps.map fun (p, borrow) => { p with borrow }) d.resultType body { maxJp := 0, maxVar := r.idx }

/-- Copies `root` and what it reaches from the module `mod`. `x` is the constant of the present module that calls it, and `n` the name of
the function that `x` stands for. -/
def copy (mod root x n : Name) (subst : Array (Name × Name)) : CoreM Unit := do
  let src ← importModules #[{ module := mod }] {} (leakEnv := true)
  let here ← getEnv
  let mut ρ : NameMap Name := {}
  for (d, c) in subst do
    let some i := src.find? d | throwError "native_code: no constant `{d}` in `{mod}`"
    unless i.type == (← getConstInfo c).type do throwError "native_code: `{d}` and `{c}` have different types"
    ρ := ρ.insert d c
  let (_, s) := (visit here src ρ root).run {}
  unless s.failures.isEmpty do throwError "native_code: {"\n".intercalate s.failures.toList}"
  let some d := s.functions.back? | throwError "native_code: `{root}` is imported already"
  for d in s.functions do add ρ d
  let some sig ← getImpureSignature? x | throwError "native_code: no code for `{x}`"
  add ρ (← adapt d n sig)

/-- An entry `d := c` of `native_code`. -/
syntax nativeSubst := ident " := " ident

/-- `native_code x : T := f from M with d := c, …` makes `x : T` the machine code of the function `f` of the module `M`, without an import of
`M`. Each `d` is a constant made by `initialize` that `f` reads, and `c` the constant that takes its place. -/
elab "native_code " x:ident " : " t:term " := " f:ident " from " m:ident " with " is:nativeSubst,* : command => do
  let subst ← is.getElems.mapM fun i => match i with
    | `(nativeSubst| $d:ident := $c:ident) => do pure (d.getId, ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload c)
    | _ => Elab.throwUnsupportedSyntax
  let x' := (← getCurrNamespace) ++ x.getId
  let n := x' ++ `code
  let e ← `(Parser.Attr.externEntry| $(Syntax.mkStrLit (getSymbolStem (← getEnv) n)):str)
  Elab.Command.elabCommand (← `(command| @[extern $e] opaque $x : $t))
  Elab.Command.liftCoreM <| copy m.getId f.getId x' n subst

end Hydropus.NativeCopy
