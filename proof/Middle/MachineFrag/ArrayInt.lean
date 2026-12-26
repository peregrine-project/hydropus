import Middle.MachineFrag.FOReal

/-!
# The `Array` and `Int` operations as first-order realizers

The operation set: the `@[extern]` operations of
`Array` and `Int` that the benchmark suite's closures reach, and the `@[extern]` constructors
`Array.mk`, `Int.ofNat`, `Int.negSucc`, which the eraser emits as axioms under
`extern := .preferAxiom`. Each is a function on first-order values (`FV`) in the table `aiTable`,
so `RAI sig := RFON sig aiTable` (`RFO sig aiTable`, else `RNatS`) is a realizer with a check for
every signature `sig` that contains `baseSig` (by `instRealizerCheckRFON`, `FOReal.lean`).

Value encodings (constructor spines, as the eraser builds them: the type parameters are `□`):
* `Int`: `Int.ofNat (enc n)`, `Int.negSucc (enc n)` (`intV`; `intT` of `RealizerInt.lean`).
* `List`: `List.nil □`, `List.cons □ x xs` (`listV`).
* `Array`: `Array.mk □ l` with `l` a list (`arrV`).
* `Bool`, `Decidable`: as `RNatS` (`boolT`, `Decidable.intro □ (boolT b) □`).
* `Inhabited`: `Inhabited.mk □ d` (the instance argument of `Array.get!Internal`).

The functions are Lean's own operations on the decoded values (`Int.add`, `List.set`, ...), so
that the logical definitions of the unary program compute them. The element values of an
array are first-order values with the constructors of `sig`; an array holding a closure is not
decoded (the realizer returns no value: the binary run is stuck there).
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)

namespace Middle.MachineFrag

open Middle.LBoxNat

/-! ## Inductives and value encodings -/

def arrInd : InductiveId := { mutualBlockName := mutualBlockKername (``Array :: List.nil), idx := 0 }
def listInd : InductiveId := { mutualBlockName := mutualBlockKername (``List :: List.nil), idx := 0 }
def inhInd : InductiveId := { mutualBlockName := mutualBlockKername (``Inhabited :: List.nil), idx := 0 }

/-- The signature of the encodings: `Int` (two constructors of one field), `List` (one
parameter; `nil`, `cons` with two fields), `Array` (one parameter, one field), `Bool`,
`Decidable` (one parameter, two fields), `Inhabited` (one parameter, one field). -/
def baseSig : Sig :=
  (intInd, 0, 1) :: (intInd, 1, 1) :: (listInd, 0, 1) :: (listInd, 1, 3) :: (arrInd, 0, 2) ::
    (AsmNat.boolInd, 0, 0) :: (AsmNat.boolInd, 1, 0) :: (AsmNat.decInd, 0, 3) :: (inhInd, 0, 2) ::
    List.nil

def boolV (b : Bool) : FV := .ctor AsmNat.boolInd (if b then 1 else 0) List.nil

def decV (b : Bool) : FV := .ctor AsmNat.decInd 0 (.box :: boolV b :: .box :: List.nil)

def intV : Int → FV
  | .ofNat n => .ctor intInd 0 (.nat n :: List.nil)
  | .negSucc n => .ctor intInd 1 (.nat n :: List.nil)

def listV : List FV → FV
  | List.nil => .ctor listInd 0 (.box :: List.nil)
  | x :: xs => .ctor listInd 1 (.box :: x :: listV xs :: List.nil)

def arrV (xs : List FV) : FV := .ctor arrInd 0 (.box :: listV xs :: List.nil)

def asNat : FV → Option Nat
  | .nat n => some n
  | _ => none

def asInt : FV → Option Int
  | .ctor i 0 (.nat n :: List.nil) => if indEq i intInd then some (.ofNat n) else none
  | .ctor i 1 (.nat n :: List.nil) => if indEq i intInd then some (.negSucc n) else none
  | _ => none

def asList : FV → Option (List FV)
  | .ctor i 0 (.box :: List.nil) => if indEq i listInd then some List.nil else none
  | .ctor i 1 (.box :: x :: xs :: List.nil) => if indEq i listInd then (asList xs).map (x :: ·) else none
  | _ => none

def asArr : FV → Option (List FV)
  | .ctor i 0 (.box :: l :: List.nil) => if indEq i arrInd then asList l else none
  | _ => none

/-- The default value of an `Inhabited` instance. -/
def asInh : FV → Option FV
  | .ctor i 0 (.box :: d :: List.nil) => if indEq i inhInd then some d else none
  | _ => none

/-! ## The operations -/

/-- The element at an index. -/
def nth? {α : Type} : List α → Nat → Option α
  | List.nil, _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth? xs n


def opInt1 (f : Int → FV) : List FV → Option FV
  | (a :: List.nil) => (asInt a).map f
  | _ => none

def opInt2 (f : Int → Int → FV) : List FV → Option FV
  | (a :: b :: List.nil) => match asInt a, asInt b with
    | some x, some y => some (f x y)
    | _, _ => none
  | _ => none

/-- Two integers and the erased proof (`Int.divExact x y h`). -/
def opInt2B (f : Int → Int → FV) : List FV → Option FV
  | (a :: b :: .box :: List.nil) => match asInt a, asInt b with
    | some x, some y => some (f x y)
    | _, _ => none
  | _ => none

def opNatInt (f : Nat → Int) : List FV → Option FV
  | (a :: List.nil) => (asNat a).map fun n => intV (f n)
  | _ => none

/-- `Array.mk □ l`. -/
def opArrMk : List FV → Option FV
  | (_ :: l :: List.nil) => (asList l).map arrV
  | _ => none

/-- `Array.size □ a`. -/
def opArrSize : List FV → Option FV
  | (_ :: a :: List.nil) => (asArr a).map fun xs => .nat xs.length
  | _ => none

/-- `Array.toList □ a`: the projection to the list of the elements. -/
def opArrToList : List FV → Option FV
  | (_ :: a :: List.nil) => (asArr a).map listV
  | _ => none

/-- `Array.push □ a v`. -/
def opArrPush : List FV → Option FV
  | (_ :: a :: v :: List.nil) => (asArr a).map fun xs => arrV (xs ++ (v :: List.nil))
  | _ => none

/-- `Array.get!Internal □ inst a i`: the element, or the instance's default out of bounds. -/
def opArrGetBang : List FV → Option FV
  | (_ :: inst :: a :: i :: List.nil) => match asInh inst, asArr a, asNat i with
    | some d, some xs, some n => some ((nth? xs n).getD d)
    | _, _, _ => none
  | _ => none

/-- `Array.getInternal □ a i □` (the proof of `i < a.size` erased): the element; no value out of
bounds (the source has a proof that the index is in bounds). -/
def opArrGet : List FV → Option FV
  | (_ :: a :: i :: _ :: List.nil) => match asArr a, asNat i with
    | some xs, some n => nth? xs n
    | _, _ => none
  | _ => none

/-- `Array.set! □ a i v`: `List.set` (no change out of bounds). -/
def opArrSetBang : List FV → Option FV
  | (_ :: a :: i :: v :: List.nil) => match asArr a, asNat i with
    | some xs, some n => some (arrV (xs.set n v))
    | _, _ => none
  | _ => none

/-- `Array.swap □ a i j □ □`. -/
def opArrSwap : List FV → Option FV
  | (_ :: a :: i :: j :: _ :: _ :: List.nil) => match asArr a, asNat i, asNat j with
    | some xs, some m, some n => match nth? xs m, nth? xs n with
      | some x, some y => some (arrV ((xs.set m y).set n x))
      | _, _ => none
    | _, _, _ => none
  | _ => none

/-- `Array.emptyWithCapacity □ c`. -/
def opArrEmpty : List FV → Option FV
  | (_ :: c :: List.nil) => (asNat c).map fun _ => arrV List.nil
  | _ => none

/-- `Array.set □ a i v □` (the proof of `i < a.size` erased): `List.set`; no value out
of bounds (the source has a proof that the index is in bounds). -/
def opArrSet : List FV → Option FV
  | (_ :: a :: i :: v :: _ :: List.nil) => match asArr a, asNat i with
    | some xs, some n => if n < xs.length then some (arrV (xs.set n v)) else none
    | _, _ => none
  | _ => none

/-- `Array.pop □ a`: the list without its last element. -/
def opArrPop : List FV → Option FV
  | (_ :: a :: List.nil) => (asArr a).map fun xs => arrV xs.dropLast
  | _ => none

/-- `Array.replicate □ n v`. -/
def opArrReplicate : List FV → Option FV
  | (_ :: n :: v :: List.nil) => (asNat n).map fun k => arrV (List.replicate k v)
  | _ => none

/-- `Array.swapIfInBounds □ a i j`: `Array.swap` when both indices are in bounds,
otherwise the array unchanged. -/
def opArrSwapIf : List FV → Option FV
  | (_ :: a :: i :: j :: List.nil) => match asArr a, asNat i, asNat j with
    | some xs, some m, some n => match nth? xs m, nth? xs n with
      | some x, some y => some (arrV ((xs.set m y).set n x))
      | _, _ => some (arrV xs)
    | _, _, _ => none
  | _ => none

/-- The table: the `@[extern]` `Array` and `Int` operations and
constructors that the closures of the benchmark suite reach. -/
def aiOps : List (Name × Nat × (List FV → Option FV)) :=
  (``Int.ofNat, 1, opNatInt Int.ofNat) ::
    (``Int.negSucc, 1, opNatInt Int.negSucc) ::
    (``Int.add, 2, opInt2 fun x y => intV (x + y)) ::
    (``Int.sub, 2, opInt2 fun x y => intV (x - y)) ::
    (``Int.mul, 2, opInt2 fun x y => intV (x * y)) ::
    (``Int.neg, 1, opInt1 fun x => intV (-x)) ::
    (``Int.ediv, 2, opInt2 fun x y => intV (x / y)) ::
    (``Int.emod, 2, opInt2 fun x y => intV (x % y)) ::
    (``Int.decEq, 2, opInt2 fun x y => decV (decide (x = y))) ::
    (``Array.mk, 2, opArrMk) ::
    (``Array.size, 2, opArrSize) ::
    (``Array.toList, 2, opArrToList) ::
    (``Array.push, 3, opArrPush) ::
    (``Array.getInternal, 4, opArrGet) ::
    (``Array.get!Internal, 4, opArrGetBang) ::
    (``Array.set!, 4, opArrSetBang) ::
    (``Array.swap, 6, opArrSwap) ::
    (``Array.emptyWithCapacity, 2, opArrEmpty) ::
    -- The other `@[extern]` `Array` operations with `Nat` indices that Lean v4.36.0
    -- declares (`Init/Prelude.lean`, `Init/Data/Array/{Basic,Set}.lean`); appended, the entries
    -- above keep their order. The `USize`-indexed `usize`, `uget`, `uset` are in `uintTbl`.
    (``Array.mkEmpty, 2, opArrEmpty) ::
    (``Array.set, 5, opArrSet) ::
    (``Array.pop, 2, opArrPop) ::
    (``Array.replicate, 3, opArrReplicate) ::
    (``Array.swapIfInBounds, 4, opArrSwapIf) ::
    -- The other `@[extern]` operations of `Int` with integer arguments
    -- (`Middle.Feat.Int.intTbl`, Lean v4.36.0).
    (``Int.tdiv, 2, opInt2 fun x y => intV (Int.tdiv x y)) ::
    (``Int.tmod, 2, opInt2 fun x y => intV (Int.tmod x y)) ::
    (``Int.decLt, 2, opInt2 fun x y => decV (decide (x < y))) ::
    (``Int.decLe, 2, opInt2 fun x y => decV (decide (x ≤ y))) ::
    (``Int.decNonneg, 1, opInt1 fun x => decV (decide (0 ≤ x))) ::
    (``Int.natAbs, 1, opInt1 fun x => FV.nat x.natAbs) ::
    -- The `Int` table, run 3: `Int.divExact x y h = x / y`, the proof `h` erased.
    (``Int.divExact, 3, opInt2B fun x y => intV (x / y)) :: List.nil

/-! ## The λ□ declarations of the encodings -/

def listBody : OneInductiveBody :=
  { name := "List", propositional := false,
    ctors := { name := "List.nil", nargs := 0 } :: { name := "List.cons", nargs := 2 } :: List.nil,
    projs := List.nil }

def arrBody : OneInductiveBody :=
  { name := "Array", propositional := false, ctors := { name := "Array.mk", nargs := 1 } :: List.nil,
    projs := { name := "0" } :: List.nil }

def boolBody : OneInductiveBody :=
  { name := "Bool", propositional := false,
    ctors := { name := "Bool.false", nargs := 0 } :: { name := "Bool.true", nargs := 0 } :: List.nil,
    projs := List.nil }

def decBody : OneInductiveBody :=
  { name := "Decidable", propositional := false, ctors := { name := "Decidable.intro", nargs := 2 } :: List.nil,
    projs := { name := "0" } :: { name := "1" } :: List.nil }

def inhBody : OneInductiveBody :=
  { name := "Inhabited", propositional := false, ctors := { name := "Inhabited.mk", nargs := 1 } :: List.nil,
    projs := { name := "0" } :: List.nil }

def intBodyE : OneInductiveBody :=
  { name := "Int", propositional := false,
    ctors := { name := "Int.ofNat", nargs := 1 } :: { name := "Int.negSucc", nargs := 1 } :: List.nil,
    projs := List.nil }

/-- The λ□ declarations of the inductives of the encodings, as the eraser registers them
(`register_inductive`: parameters, constructors with their full names and numbers of fields,
the projections of a structure). -/
def encDecls : GlobalDeclarations :=
  (listInd.mutualBlockName, .inductiveDecl { npars := 1, bodies := listBody :: List.nil }) ::
    (arrInd.mutualBlockName, .inductiveDecl { npars := 1, bodies := arrBody :: List.nil }) ::
    (intInd.mutualBlockName, .inductiveDecl { npars := 0, bodies := intBodyE :: List.nil }) ::
    (AsmNat.boolInd.mutualBlockName, .inductiveDecl { npars := 0, bodies := boolBody :: List.nil }) ::
    (AsmNat.decInd.mutualBlockName, .inductiveDecl { npars := 1, bodies := decBody :: List.nil }) ::
    (inhInd.mutualBlockName, .inductiveDecl { npars := 1, bodies := inhBody :: List.nil }) :: List.nil

/-- The environment extended at the end by the declarations of the encodings that it does not
declare (`extInds` for the other direction, deviation D3 of the front on programs). -/
def withEnc (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv ++ encDecls.filter fun d => (lenv.find? (·.1 == d.1)).isNone

/-- The names of the operation set. -/
def aiNames : List Name := aiOps.map (·.1)

/-- The table as a function of kernel names. -/
def aiTable : FOTable := fun c =>
  (aiOps.find? fun e => toKername e.1 == c).map fun e => (e.2.1, e.2.2)

/-- **The realizer of the `Array` and `Int` operations with `RNatS`**, for the signature `sig`
of the values that may occur (`baseSig` and the constructors of the array elements). -/
def RAI (sig : Sig) : Realizer := RFON sig aiTable

instance instRealizerCheckRAI (sig : Sig) : RealizerCheck (RAI sig) := instRealizerCheckRFON _ _

theorem keepsRes_RAI (sig : Sig) : KeepsRes (RAI sig) (keepSig sig) := keepsRes_RFON sig aiTable

end Middle.MachineFrag
