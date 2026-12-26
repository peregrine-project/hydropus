import LBBoundary.Parse.Lex
import LcnfProof.PassBN.Compile

/-!
# The reader of λpure programs in Peregrine's format

The format is that of `peregrine lambdapure` and `peregrine lean-ir` (`theories/lambdapure/Read.v`, `Syntax.v` of
Peregrine). `readProg s` reads the text with the verified S-expression reader `LBBoundary.Parse.parseSX` and decodes it to
declarations of Lean's λpure (`Decl .impure`). All functions are total.

* A variable `n` of the format is `vId n`. The binder names and the type names of a `cases` are not in the format; they have
  no meaning (`LcnfProof.Impure.evalCode` does not read them).
* `extern_decl` has no code: it is left out. A call of its name is then a call of a builtin, of a declaration with that name, or stuck.
* Two declarations with code of one name are refused. Names are compared as Lean names: `f` and `«f»` are one name, and so are
  `a.1` and `a.01`. A number may have leading zeros and underscores, as in Lean.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.LPure.Link

open LBBoundary.Parse (SX parseSX render)

/-- The errors of the reader and of `toHyd` are messages. -/
abbrev E := Except String

/-- The message of a decoder that finds something else. -/
def bad {α : Type} (what : String) (e : SX) : E α := .error s!"expected {what}, got {((render e).take 80).toString}"

/-- The type constant `n`. -/
def tcon (n : Name) : Lean.Expr := .const n []

/-- The type of objects and boxed scalars. -/
def tobj : Lean.Expr := tcon `tobj

/-- The types of the format. -/
def tyTable : List (String × Name) :=
  [("obj", `obj), ("tobj", `tobj), ("tagged", `tagged), ("u8", ``UInt8), ("u16", ``UInt16),
   ("u32", ``UInt32), ("u64", ``UInt64), ("usize", ``USize), ("float", ``Float),
   ("float32", ``Float32), ("erased", ``lcErased), ("void", ``lcVoid)]

/-- The Lean name that prints as `s`, if there is one, else the one-component name `s`. -/
def rdName (s : String) : Name := match s.toName with | .anonymous => .mkSimple s | n => n

def rdNat : SX → E Nat
  | .raw s => match s.toNat? with | some n => .ok n | none => bad "a number" (.raw s)
  | e => bad "a number" e

def rdStr : SX → E String
  | .str s => .ok s
  | e => bad "a string" e

/-- The variable `n` of the format. -/
def vId (n : Nat) : FVarId := ⟨.num `lp n⟩

def rdVar (e : SX) : E FVarId := vId <$> rdNat e

def rdTy : SX → E Lean.Expr
  | .raw s => match tyTable.lookup s with | some n => .ok (tcon n) | none => .error s!"unknown type {s}"
  | e => bad "a type" e

/-- The type of a binder; the mark of an enumeration is dropped. -/
def rdBTy : SX → E Lean.Expr
  | .list [.raw "enum", _, t] => rdTy t
  | e => rdTy e

/-- A binder of the type `t`. -/
def mkParam (x : FVarId) (t : Lean.Expr) : Param .impure :=
  { fvarId := x, binderName := `x, type := t, borrow := false }

/-- A `let` of the type `t`. -/
def mkLet (x : FVarId) (t : Lean.Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := x, binderName := `x, type := t, value := v }

def rdParam : SX → E (Param .impure)
  | .list [x, t] => do return mkParam (← rdVar x) (← rdBTy t)
  | e => bad "a parameter" e

def rdParams : SX → E (List (Param .impure))
  | .list l => l.mapM rdParam
  | e => bad "a list of parameters" e

def rdCI : SX → E CtorInfo
  | .list [.raw "ctor_info", n, c, s, u, ss] => do
    return { name := rdName (← rdStr n), cidx := ← rdNat c, size := ← rdNat s, usize := ← rdNat u, ssize := ← rdNat ss }
  | e => bad "a ctor_info" e

def rdArg : SX → E (Arg .impure)
  | .raw "erased" => .ok .erased
  | .list [.raw "var", x] => do return .fvar (← rdVar x)
  | e => bad "an argument" e

def rdArgs : SX → E (Array (Arg .impure))
  | .list l => List.toArray <$> l.mapM rdArg
  | e => bad "a list of arguments" e

/-- A literal of `w` bits. -/
def rdLit (w : Nat) (e : SX) : E Nat := do
  let n ← rdNat e
  if n < 2 ^ w then .ok n else .error s!"the literal {n} does not have {w} bits"

def rdValue : SX → E (LetValue .impure)
  | .raw "erased" => .ok .erased
  | .list [.raw "lit_nat", n] => do return .lit (.nat (← rdNat n))
  | .list [.raw "lit_str", s] => do return .lit (.str (← rdStr s))
  | .list [.raw "lit_u8", n] => do return .lit (.uint8 (.ofNat (← rdLit 8 n)))
  | .list [.raw "lit_u16", n] => do return .lit (.uint16 (.ofNat (← rdLit 16 n)))
  | .list [.raw "lit_u32", n] => do return .lit (.uint32 (.ofNat (← rdLit 32 n)))
  | .list [.raw "lit_u64", n] => do return .lit (.uint64 (.ofNat (← rdLit 64 n)))
  | .list [.raw "lit_usize", n] => do return .lit (.usize (.ofNat (← rdLit 64 n)))
  | .list [.raw "ctor", ci, a] => do return .ctor (← rdCI ci) (← rdArgs a)
  | .list [.raw "oproj", i, x] => do return .oproj (← rdNat i) (← rdVar x)
  | .list [.raw "uproj", i, x] => do return .uproj (← rdNat i) (← rdVar x)
  | .list [.raw "sproj", n, o, x] => do return .sproj (← rdNat n) (← rdNat o) (← rdVar x)
  | .list [.raw "fap", f, a] => do return .fap (rdName (← rdStr f)) (← rdArgs a)
  | .list [.raw "pap", f, a] => do return .pap (rdName (← rdStr f)) (← rdArgs a)
  | .list [.raw "ap", x, a] => do return .fvar (← rdVar x) (← rdArgs a)
  | e => bad "a value" e

mutual
def rdCode : SX → E (Code .impure)
  | .raw "unreach" => .ok (.unreach tobj)
  | .list [.raw "let", x, t, v, k] => do
    return .let (mkLet (← rdVar x) (← rdBTy t) (← rdValue v)) (← rdCode k)
  | .list [.raw "jp", j, ps, b, k] => do
    return .jp (.mk (← rdVar j) `jp (← rdParams ps).toArray tobj (← rdCode b)) (← rdCode k)
  | .list [.raw "jmp", j, a] => do return .jmp (← rdVar j) (← rdArgs a)
  | .list [.raw "cases", x, .list alts] => do
    return .cases ⟨`passB, tobj, ← rdVar x, (← rdAlts alts).toArray⟩
  | .list [.raw "ret", x] => do return .return (← rdVar x)
  | .list [.raw "uset", x, i, y, k] => do
    return .uset (← rdVar x) (← rdNat i) (← rdVar y) (← rdCode k)
  | .list [.raw "sset", x, n, o, y, t, k] => do
    return .sset (← rdVar x) (← rdNat n) (← rdNat o) (← rdVar y) (← rdTy t) (← rdCode k)
  | e => bad "code" e

def rdAlts : List SX → E (List (Alt .impure))
  | [] => .ok []
  | a :: l => do return (← rdAlt a) :: (← rdAlts l)

def rdAlt : SX → E (Alt .impure)
  | .list [.raw "alt", ci, k] => do return .ctorAlt (← rdCI ci) (← rdCode k)
  | .list [.raw "default", k] => do return .default (← rdCode k)
  | e => bad "an alternative" e
end

/-- A declaration with code. -/
def mkDecl (f : Name) (ps : List (Param .impure)) (t : Lean.Expr) (b : Code .impure) : Decl .impure :=
  { name := f, levelParams := [], type := t, params := ps.toArray, value := .code b, inlineAttr? := none }

/-- A declaration; `none` for one without code. -/
def rdDecl : SX → E (Option (Decl .impure))
  | .list [.raw "decl", n, ps, t, b] => do
    return some (mkDecl (rdName (← rdStr n)) (← rdParams ps) (← rdTy t) (← rdCode b))
  | .list (.raw "extern_decl" :: _) => .ok none
  | e => bad "a declaration" e

/-- A program: the name of its entry and its declarations. -/
structure Prog where
  entry : Name
  decls : Array (Decl .impure)

/-- The decoder of a program. The sections `externs`, `inductives` and `expected` are not used. -/
def rdProg : SX → E Prog
  | .list [.raw "impure_program", n, .list (.raw "decls" :: ds), _, _, _] => do
    let ds := (← ds.mapM rdDecl).filterMap id
    if (ds.map (·.name)).Nodup then return ⟨rdName (← rdStr n), ds.toArray⟩
    else .error "two declarations of one name"
  | e => bad "an impure_program" e

/-- **The reader.** -/
def readProg (s : String) : E Prog := parseSX s >>= rdProg

end Middle.LPure.Link
