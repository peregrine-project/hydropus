import Lean.Compiler.LCNF.PhaseExt
import LcnfProof.Semantics
import LcnfProof.Sim.Fragment

/-!
# The semantics of mono-phase LCNF

The mono phase of the compiler is `Code .pure` too; what differs is the program that an
interpreter reads. This file gives the program of an environment at the mono phase, `monoProgOf`:

* `decl?` is the mono-phase declaration (`getDeclCore? env monoExt`), with its fixed-width literals
  (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`; `Char` is a `UInt32` at the mono phase) replaced
  by `Nat` literals of the same value (`normCode`). A fixed-width number is a `Val.nat` below
  `2 ^ w`; its builtins compute modulo `2 ^ w` (`uintPrims`). `USize` has `System.Platform.numBits`
  bits.
* `Decidable` is represented as `Bool` at the mono phase: `Nat.decEq`, `Nat.decLt`, `Nat.decLe` and
  the fixed-width comparisons return `Bool.true`/`Bool.false` (`monoNatPrims`), and the code
  `cases` on them with `Bool` alternatives. (At the base phase they return `Decidable.intro`.)
* The output of `structProjCases` (a `cases` with one alternative on a structure instead of `proj`)
  and of `toMono` (a structure with one relevant field represented as that field) need nothing new:
  they are ordinary `cases` and `let`s.
* `Array` values are `Array.mk □ l` with `l` a list value; `Array.size`, `Array.uget`,
  `Array.get!Internal`, `Array.push`, `Array.mkEmpty`, `Array.emptyWithCapacity` and
  `Array.mkArray0` are builtins (`arrayPrims`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Mono

/-! ## Literals -/

/-- A fixed-width literal as a `Nat` literal. -/
def normLit : LitValue → LitValue
  | .uint8 v => .nat v.toNat
  | .uint16 v => .nat v.toNat
  | .uint32 v => .nat v.toNat
  | .uint64 v => .nat v.toNat
  | .usize v => .nat v.toNat
  | l => l

def normLetValue : LetValue .pure → LetValue .pure
  | .lit l => .lit (normLit l)
  | v => v

mutual
  /-- Replace the fixed-width literals of the code by `Nat` literals. -/
  partial def normCode : Code .pure → Code .pure
    | .let d k => .let { d with value := normLetValue d.value } (normCode k)
    | .fun d k _ => .fun (normFun d) (normCode k)
    | .jp d k => .jp (normFun d) (normCode k)
    | .cases ⟨n, t, x, alts⟩ => .cases ⟨n, t, x, alts.map normAlt⟩
    | c => c

  partial def normFun : FunDecl .pure → FunDecl .pure
    | .mk x n ps t v => .mk x n ps t (normCode v)

  partial def normAlt : Alt .pure → Alt .pure
    | .alt c ps k _ => .alt c ps (normCode k)
    | .default k => .default (normCode k)
    | a => a
end

def normDecl (d : Decl .pure) : Decl .pure :=
  match d.value with
  | .code c => { d with value := .code (normCode c) }
  | .extern _ => d

/-! ## Builtins -/

/-- The Nat builtins of the base phase, with `Decidable` results as `Bool`. -/
def monoNatPrims (perturb : Bool := false) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  (natPrims perturb c).map fun (ar, f) => (ar, fun vs => (f vs).map fun
    | .ctor ``Decidable.intro [_, b, _] => b
    | v => v)

def u2 (w : Nat) (f : Nat → Nat → Nat) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (.nat (f a b % 2 ^ w)) | _ => none)

def u1 (w : Nat) (f : Nat → Nat) : Nat × (List Val → Option Val) :=
  (1, fun | [.nat a] => some (.nat (f a % 2 ^ w)) | _ => none)

def ub (f : Nat → Nat → Bool) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (boolV (f a b)) | _ => none)

/-- The fixed-width types, with their widths. -/
def uintTypes : List (Name × Nat) :=
  [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64), (`USize, System.Platform.numBits)]

/-- The builtins of a fixed-width type of width `w`, by the last component of their name. -/
def uintOp (ty : Name) (w : Nat) : String → Option (Nat × (List Val → Option Val))
  | "add" => some <| u2 w (· + ·)
  | "sub" => some <| u2 w fun a b => a + (2 ^ w - b)
  | "mul" => some <| u2 w (· * ·)
  | "div" => some <| u2 w (· / ·)
  | "mod" => some <| u2 w (· % ·)
  | "land" => some <| u2 w (· &&& ·)
  | "lor" => some <| u2 w (· ||| ·)
  | "xor" => some <| u2 w (· ^^^ ·)
  | "shiftLeft" => some <| u2 w fun a b => a <<< (b % w)
  | "shiftRight" => some <| u2 w fun a b => a >>> (b % w)
  | "complement" => some <| u1 w fun a => 2 ^ w - 1 - a
  | "neg" => some <| u1 w fun a => 2 ^ w - a
  | "log2" => some <| u1 w Nat.log2
  | "ofNat" | "ofNatLCNF" | "ofNatTruncate" => some <| u1 w id
  | "toNat" => some <| u1 w id
  | "toUInt8" => some <| u1 8 id
  | "toUInt16" => some <| u1 16 id
  | "toUInt32" => some <| u1 32 id
  | "toUInt64" => some <| u1 64 id
  | "toUSize" => some <| u1 System.Platform.numBits id
  | "decEq" | "beq" => some <| ub (· == ·)
  | "decLt" | "blt" => some <| ub fun a b => decide (a < b)
  | "decLe" | "ble" => some <| ub fun a b => decide (a ≤ b)
  | _ => let _ := ty; none

/-- The builtins of the fixed-width types: `UInt8.add` and so on, and `Nat.toUInt8` and so on. -/
def uintPrims (c : Name) : Option (Nat × (List Val → Option Val)) :=
  match c with
  | .str (.str .anonymous "Nat") s =>
    uintTypes.findSome? fun (ty, w) => if s == "to" ++ ty.toString then some (u1 w id) else none
  | .str ty s => (uintTypes.find? (·.1 == ty)).bind fun (_, w) => uintOp ty w s
  | _ => none

/-- An array value. -/
def arrV (l : List Val) : Val := .ctor ``Array.mk [.erased, l.foldr (fun a t => .ctor ``List.cons [.erased, a, t]) (.ctor ``List.nil [.erased])]

/-- The elements of a list value. -/
def listOf? : Val → Option (List Val)
  | .ctor ``List.nil [_] => some []
  | .ctor ``List.cons [_, a, t] => (listOf? t).map (a :: ·)
  | _ => none

def arrOf? : Val → Option (List Val)
  | .ctor ``Array.mk [_, l] => listOf? l
  | _ => none

/-- The `Array` builtins that the corpus reaches. -/
def arrayPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Array.size => some (2, fun | [_, a] => (arrOf? a).map (.nat ·.length) | _ => none)
  | ``Array.uget => some (4, fun | [_, a, .nat i, _] => (arrOf? a).bind (·[i]?) | _ => none)
  | ``Array.get!Internal =>
    some (4, fun | [_, d, a, .nat i] => (arrOf? a).map fun l => l[i]?.getD d | _ => none)
  | ``Array.push => some (3, fun | [_, a, x] => (arrOf? a).map fun l => arrV (l ++ [x]) | _ => none)
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => some (2, fun _ => some (arrV []))
  | ``Array.mkArray0 => some (1, fun _ => some (arrV []))
  | _ => none

/-- An `Int` value: `Int.ofNat n` or `Int.negSucc n`, the constructors of `Int`. -/
def intV : Int → Val
  | .ofNat n => .ctor ``Int.ofNat [.nat n]
  | .negSucc n => .ctor ``Int.negSucc [.nat n]

def intOf? : Val → Option Int
  | .ctor ``Int.ofNat [.nat n] => some (.ofNat n)
  | .ctor ``Int.negSucc [.nat n] => some (.negSucc n)
  | _ => none

def i2 (f : Int → Int → Val) : Nat × (List Val → Option Val) :=
  (2, fun | [a, b] => do f (← intOf? a) (← intOf? b) | _ => none)

def i1 (f : Int → Val) : Nat × (List Val → Option Val) :=
  (1, fun | [a] => do f (← intOf? a) | _ => none)

/-- The natively implemented `Int` operations, with `Decidable` results as `Bool`. -/
def intPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Int.add => some <| i2 fun a b => intV (a + b)
  | ``Int.sub => some <| i2 fun a b => intV (a - b)
  | ``Int.mul => some <| i2 fun a b => intV (a * b)
  | ``Int.ediv => some <| i2 fun a b => intV (a / b)
  | ``Int.emod => some <| i2 fun a b => intV (a % b)
  | ``Int.tdiv => some <| i2 fun a b => intV (a.tdiv b)
  | ``Int.tmod => some <| i2 fun a b => intV (a.tmod b)
  | ``Int.neg => some <| i1 fun a => intV (-a)
  | ``Int.natAbs => some <| i1 fun a => .nat a.natAbs
  | ``Int.toNat => some <| i1 fun a => .nat a.toNat
  | ``Int.decEq => some <| i2 fun a b => boolV (a == b)
  | ``Int.decLt => some <| i2 fun a b => boolV (decide (a < b))
  | ``Int.decLe => some <| i2 fun a b => boolV (decide (a ≤ b))
  | _ => none

/-- `Char` and bit-vector conversions of the mono phase, where `Char` and `BitVec w` are
represented as numbers. -/
def charPrims : Name → Option (Nat × (List Val → Option Val))
  | ``Char.ofNatAux => some (2, fun | [.nat n, _] => some (.nat n) | _ => none)
  | ``UInt32.ofBitVec | ``UInt8.ofBitVec | ``UInt16.ofBitVec | ``UInt64.ofBitVec
  | ``USize.ofBitVec => some (1, fun | [.nat n] => some (.nat n) | _ => none)
  | _ => none

/-- The builtins of the mono phase. -/
def monoPrims (perturb : Bool := false) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  (monoNatPrims perturb c).orElse fun _ => (uintPrims c).orElse fun _ =>
    (arrayPrims c).orElse fun _ => (intPrims c).orElse fun _ => charPrims c

/-- The program of an environment at the mono phase. -/
def monoProgOf (env : Environment) (perturb : Bool := false) : Prog where
  decl? n := if (monoPrims false n).isSome then none else (getDeclCore? env monoExt n).map normDecl
  ctor? n := match env.find? n with
    | some (.ctorInfo c) => some (c.numParams, c.numFields)
    | _ => none
  prim? := monoPrims perturb

end LcnfProof.Mono
