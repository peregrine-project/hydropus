import Middle.Feat.Array.Ops

/-!
# The `Array` operations with arrays encoded by their lists

On the kernel front an array is the constructor spine `Array.mk □ l` that the eraser
builds (`arrE`, `Ops.lean`). On the LCNF front the translation never builds `Array.mk` itself: an
array exists only as the result of an operation without LCNF code (a builtin), so its encoding is
the realizer's choice. `Array.mk` is `@[extern]`, and the environment condition `EnvWf`
excludes extern constructors (`nsAgree_not_extern`, `LcnfChecked.lean`), so this front encodes an
array by its list of elements: `listE enc xs = listV (xs.toList.map enc)`.

* `listOps`: the thirteen `Array` operations of the realiser table other than the constructor
  `Array.mk`, as functions on first-order values with arrays as lists (`lopPush`, …);
* `lop_push`, …: each computes Lean's operation on the encodings, for every argument (as
  `op_push`, … of `Ops.lean` for the `Array.mk` encoding).
-/

open Lean EraseProof

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## The value relation -/

/-- The first-order value of a Lean array on the LCNF front: the list of its elements. -/
def listE {α : Type} (enc : α → FV) (xs : Array α) : FV := listV (xs.toList.map enc)

theorem asList_listE {α : Type} (enc : α → FV) (xs : Array α) :
    asList (listE enc xs) = some (xs.toList.map enc) :=
  asList_listV' _

/-! ## The operations -/

def lopSize : List FV → Option FV
  | (_ :: a :: List.nil) => (asList a).map fun xs => .nat xs.length
  | _ => none

def lopToList : List FV → Option FV
  | (_ :: a :: List.nil) => (asList a).map listV
  | _ => none

def lopPush : List FV → Option FV
  | (_ :: a :: v :: List.nil) => (asList a).map fun xs => listV (xs ++ (v :: List.nil))
  | _ => none

def lopGetBang : List FV → Option FV
  | (_ :: inst :: a :: i :: List.nil) => match asInh inst, asList a, asNat i with
    | some d, some xs, some n => some ((nth? xs n).getD d)
    | _, _, _ => none
  | _ => none

def lopGet : List FV → Option FV
  | (_ :: a :: i :: _ :: List.nil) => match asList a, asNat i with
    | some xs, some n => nth? xs n
    | _, _ => none
  | _ => none

def lopSetBang : List FV → Option FV
  | (_ :: a :: i :: v :: List.nil) => match asList a, asNat i with
    | some xs, some n => some (listV (xs.set n v))
    | _, _ => none
  | _ => none

def lopSwap : List FV → Option FV
  | (_ :: a :: i :: j :: _ :: _ :: List.nil) => match asList a, asNat i, asNat j with
    | some xs, some m, some n => match nth? xs m, nth? xs n with
      | some x, some y => some (listV ((xs.set m y).set n x))
      | _, _ => none
    | _, _, _ => none
  | _ => none

def lopEmpty : List FV → Option FV
  | (_ :: c :: List.nil) => (asNat c).map fun _ => listV List.nil
  | _ => none

def lopSet : List FV → Option FV
  | (_ :: a :: i :: v :: _ :: List.nil) => match asList a, asNat i with
    | some xs, some n => if n < xs.length then some (listV (xs.set n v)) else none
    | _, _ => none
  | _ => none

def lopPop : List FV → Option FV
  | (_ :: a :: List.nil) => (asList a).map fun xs => listV xs.dropLast
  | _ => none

def lopReplicate : List FV → Option FV
  | (_ :: n :: v :: List.nil) => (asNat n).map fun k => listV (List.replicate k v)
  | _ => none

def lopSwapIf : List FV → Option FV
  | (_ :: a :: i :: j :: List.nil) => match asList a, asNat i, asNat j with
    | some xs, some m, some n => match nth? xs m, nth? xs n with
      | some x, some y => some (listV ((xs.set m y).set n x))
      | _, _ => some (listV xs)
    | _, _, _ => none
  | _ => none

/-- **The `Array` operations with arrays as lists**, by Lean name and arity (the arities of
`aiOps`). -/
def listOps : List (Name × Nat × (List FV → Option FV)) :=
  (``Array.size, 2, lopSize) :: (``Array.toList, 2, lopToList) :: (``Array.push, 3, lopPush) ::
    (``Array.getInternal, 4, lopGet) :: (``Array.get!Internal, 4, lopGetBang) ::
    (``Array.set!, 4, lopSetBang) :: (``Array.swap, 6, lopSwap) ::
    (``Array.emptyWithCapacity, 2, lopEmpty) :: (``Array.mkEmpty, 2, lopEmpty) ::
    (``Array.set, 5, lopSet) :: (``Array.pop, 2, lopPop) :: (``Array.replicate, 3, lopReplicate) ::
    (``Array.swapIfInBounds, 4, lopSwapIf) :: List.nil

/-! ## The operations against Lean's definitions, for every argument -/

section
variable {α : Type} (enc : α → FV)

theorem lop_toList (t : FV) (xs : Array α) :
    lopToList (t :: listE enc xs :: List.nil) = some (listV (xs.toList.map enc)) := by
  simp only [listE, lopToList, asList_listV', Option.map_some]

theorem lop_size (t : FV) (xs : Array α) :
    lopSize (t :: listE enc xs :: List.nil) = some (.nat xs.size) := by
  simp [listE, lopSize, asList_listV']

theorem lop_push (t : FV) (xs : Array α) (v : α) :
    lopPush (t :: listE enc xs :: enc v :: List.nil) = some (listE enc (xs.push v)) := by
  simp [listE, lopPush, asList_listV']

theorem lop_emptyWithCapacity (t : FV) (c : Nat) :
    lopEmpty (t :: .nat c :: List.nil) = some (listE enc (Array.emptyWithCapacity c : Array α)) := by
  simp [lopEmpty, asNat, listE]

theorem lop_mkEmpty (t : FV) (c : Nat) :
    lopEmpty (t :: .nat c :: List.nil) = some (listE enc (Array.mkEmpty c : Array α)) := by
  simp [lopEmpty, asNat, listE, Array.mkEmpty]

theorem lop_getInternal (t p : FV) (xs : Array α) (i : Nat) (h : i < xs.size) :
    lopGet (t :: listE enc xs :: .nat i :: p :: List.nil) = some (enc (xs.getInternal i h)) := by
  simp [listE, lopGet, asList_listV', asNat, nth?_eq, Array.getInternal, h]

theorem lop_get!Internal [Inhabited α] (t : FV) (xs : Array α) (i : Nat) :
    lopGetBang (t :: inhV (enc default) :: listE enc xs :: .nat i :: List.nil) =
      some (enc (xs.get!Internal i)) := by
  simp [listE, lopGetBang, asInh_inhV, asList_listV', asNat, nth?_eq, Array.get!Internal]

theorem lop_set! (t : FV) (xs : Array α) (i : Nat) (v : α) :
    lopSetBang (t :: listE enc xs :: .nat i :: enc v :: List.nil) = some (listE enc (xs.set! i v)) := by
  simp [listE, lopSetBang, asList_listV', asNat, List.map_set]

theorem lop_set (t p : FV) (xs : Array α) (i : Nat) (v : α) (h : i < xs.size) :
    lopSet (t :: listE enc xs :: .nat i :: enc v :: p :: List.nil) =
      some (listE enc (xs.set i v h)) := by
  simp [listE, lopSet, asList_listV', asNat, List.map_set, h]

theorem lop_swap (t p q : FV) (xs : Array α) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    lopSwap (t :: listE enc xs :: .nat i :: .nat j :: p :: q :: List.nil) =
      some (listE enc (xs.swap i j hi hj)) := by
  simp [listE, lopSwap, asList_listV', asNat, nth?_eq, hi, hj, Array.toList_swap, List.map_set]

theorem lop_swapIfInBounds (t : FV) (xs : Array α) (i j : Nat) :
    lopSwapIf (t :: listE enc xs :: .nat i :: .nat j :: List.nil) =
      some (listE enc (xs.swapIfInBounds i j)) := by
  simp only [listE, lopSwapIf, asList_listV', asNat, nth?_eq, List.getElem?_map]
  unfold Array.swapIfInBounds
  by_cases hi : i < xs.size <;> by_cases hj : j < xs.size <;>
    simp [hi, hj, Array.toList_swap, List.map_set]

theorem lop_pop (t : FV) (xs : Array α) :
    lopPop (t :: listE enc xs :: List.nil) = some (listE enc xs.pop) := by
  simp [listE, lopPop, asList_listV', List.map_dropLast]

theorem lop_replicate (t : FV) (n : Nat) (v : α) :
    lopReplicate (t :: .nat n :: enc v :: List.nil) = some (listE enc (Array.replicate n v)) := by
  simp [lopReplicate, asNat, listE, List.map_replicate]

end

end Middle.Feat.Array
