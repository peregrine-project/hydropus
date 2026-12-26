import LcnfProof.Impure.Semantics
import LcnfProof.Mono.Semantics

/-!
# Builtins of the impure semantics

At the `toImpure` stage, a declaration implemented natively (`@[extern]`, or without code) is
called by name with `fap` (or partially applied with `pap`), with all its parameters, erased ones
included: `Nat.add x y`, `Array.push □ a x`. The builtins are those of the mono semantics
(`LcnfProof.Mono.monoPrims`), adapted to the impure representation of values:

* a `Bool` (and a `Decidable`, which is a `Bool` from the mono phase on) is a `UInt8` number,
  `0` or `1`, since `Bool` is an enumeration;
* an `Int` is an object `Int.ofNat n` or `Int.negSucc n` (constructor tags 0 and 1, one object
  field); `Int.ofNat` and `Int.negSucc` are themselves builtins at this stage (the Lean runtime's
  `lean_nat_to_int`, `lean_int_neg_succ_of_nat`);
* an `Array` is an object `Array.mk l` with one object field, the list `l` of its elements
  (`List.nil` and `List.cons` with tags 0 and 1, and 0 and 2 object fields).

The `Nat`, fixed-width, `Int` and `Char` builtins of the mono table are reused through a
conversion of their arguments and results (`ofMono`); the `Array` builtins, whose elements are
arbitrary values, and `String.decEq`, `Quot.mk` and `Quot.lcInv`, are given on `IVal` directly.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Impure

/-! ## Constructor information of the builtin types -/

def nilInfo : CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
def consInfo : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
def arrInfo : CtorInfo := { name := ``Array.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }
def intOfNatInfo : CtorInfo := { name := ``Int.ofNat, cidx := 0, size := 1, usize := 0, ssize := 0 }
def intNegSuccInfo : CtorInfo :=
  { name := ``Int.negSucc, cidx := 1, size := 1, usize := 0, ssize := 0 }

def boolI (b : Bool) : IVal := .num (if b then 1 else 0)

def listI : List IVal → IVal
  | [] => .ctor nilInfo [] []
  | x :: xs => .ctor consInfo [x, listI xs] []

def listOfI? : IVal → Option (List IVal)
  | .ctor i [] _ => if i.name == ``List.nil then some [] else none
  | .ctor i [x, xs] _ => if i.name == ``List.cons then (x :: ·) <$> listOfI? xs else none
  | _ => none

def arrI (xs : List IVal) : IVal := .ctor arrInfo [listI xs] []

def arrOfI? : IVal → Option (List IVal)
  | .ctor i [l] _ => if i.name == ``Array.mk then listOfI? l else none
  | _ => none

def intI : Int → IVal
  | .ofNat n => .ctor intOfNatInfo [.num n] []
  | .negSucc n => .ctor intNegSuccInfo [.num n] []

/-! ## Conversion to and from the mono values, for scalar builtins -/

/-- A scalar argument as a mono value. -/
def toMono? : IVal → Option Val
  | .erased => some .erased
  | .num n => some (.nat n)
  | .str s => some (.str s)
  | .ctor i [.num n] _ =>
    if i.name == ``Int.ofNat || i.name == ``Int.negSucc then some (.ctor i.name [.nat n]) else none
  | _ => none

/-- A scalar result of a mono builtin as an impure value. -/
def ofMono? : Val → Option IVal
  | .erased => some .erased
  | .nat n => some (.num n)
  | .str s => some (.str s)
  | .ctor c [] =>
    if c == ``Bool.true then some (.num 1) else if c == ``Bool.false then some (.num 0) else none
  | .ctor c [.nat n] =>
    if c == ``Int.ofNat then some (intI (.ofNat n))
    else if c == ``Int.negSucc then some (intI (.negSucc n)) else none
  | _ => none

/-- A mono builtin on scalar arguments, as an impure builtin. -/
def ofMono (b : Nat × (List Val → Option Val)) : Nat × (List IVal → Option IVal) :=
  (b.1, fun vs => do ofMono? (← b.2 (← vs.mapM toMono?)))

/-! ## Builtins on `IVal` -/

def arrayPrimsI : Name → Option (Nat × (List IVal → Option IVal))
  | ``Array.size => some (2, fun | [_, a] => (arrOfI? a).map (.num ·.length) | _ => none)
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => some (2, fun _ => some (arrI []))
  | ``Array.mkArray0 => some (1, fun _ => some (arrI []))
  | ``Array.mk => some (2, fun | [_, l] => (listOfI? l).map arrI | _ => none)
  | ``Array.push => some (3, fun | [_, a, x] => (arrOfI? a).map (arrI <| · ++ [x]) | _ => none)
  | ``Array.toList => some (2, fun | [_, a] => (arrOfI? a).map listI | _ => none)
  | ``Array.pop => some (2, fun | [_, a] => (arrOfI? a).map (arrI ·.dropLast) | _ => none)
  | ``Array.replicate => some (3, fun | [_, .num n, v] => some (arrI (List.replicate n v)) | _ => none)
  | ``Array.uget | ``Array.getInternal =>
    some (4, fun | [_, a, .num i, _] => (arrOfI? a).bind (·[i]?) | _ => none)
  | ``Array.get!Internal =>
    -- `Inhabited` is a structure with one relevant field: the instance is the default value.
    some (4, fun | [_, d, a, .num i] => (arrOfI? a).map (·[i]?.getD d) | _ => none)
  | ``Array.set | ``Array.uset =>
    some (5, fun | [_, a, .num i, v, _] => (arrOfI? a).map (arrI <| ·.set i v) | _ => none)
  | ``Array.set! | ``Array.setIfInBounds =>
    some (4, fun | [_, a, .num i, v] => (arrOfI? a).map (arrI <| ·.set i v) | _ => none)
  | ``Array.swap =>
    some (6, fun
      | [_, a, .num i, .num j, _, _] => do
        let xs ← arrOfI? a
        let x ← xs[i]?
        let y ← xs[j]?
        arrI ((xs.set i y).set j x)
      | _ => none)
  | _ => none

def miscPrimsI : Name → Option (Nat × (List IVal → Option IVal))
  | ``String.decEq => some (2, fun | [.str a, .str b] => some (boolI (a == b)) | _ => none)
  | ``Quot.mk => some (3, fun | [_, _, a] => some a | _ => none)
  | ``Quot.lcInv => some (3, fun | [_, _, q] => some q | _ => none)
  | ``Int.ofNat => some (1, fun | [.num n] => some (intI (.ofNat n)) | _ => none)
  | ``Int.negSucc => some (1, fun | [.num n] => some (intI (.negSucc n)) | _ => none)
  | _ => none

/-- The builtins of the impure semantics. With `perturb`, `Nat.add` is wrong by one. -/
def impurePrims (perturb : Bool := false) (c : Name) : Option (Nat × (List IVal → Option IVal)) :=
  (arrayPrimsI c).orElse fun _ => (miscPrimsI c).orElse fun _ =>
    (Mono.monoPrims perturb c).map ofMono

end LcnfProof.Impure
