import Middle.Inline.Arr.ImplB

/-!
# Code that opens an array or a byte array

In Lean an array is a structure with a list, and a program may build one with the constructor `Array.mk`, read the list, or match on the array. The
run-time system has another representation. Each of these is **equal to ordinary code** over the operations of the interface: a loop of `push` or a loop of
reads. So opening a primitive value needs no new operation: it is correct and takes time linear in the size.
-/

namespace Middle.Inline.Arr.ImplO

open ImplK (ofList pushAll)

universe u v w
variable {α : Type u}

/-! ## Arrays -/

/-- The first `n` elements of `a`, in front of `l`. -/
def listTo (a : Array α) (n : Nat) (l : List α) (h : n ≤ a.size) : List α := match n, h with
  | 0, _ => l
  | k + 1, h => listTo a k (a.getInternal k h :: l) (Nat.le_of_succ_le h)

/-- `Array.toList`. -/
@[noinline] def toL (a : Array α) : List α := listTo a a.size .nil (Nat.le_refl _)

theorem listTo_eq (a : Array α) (n : Nat) (l : List α) (h : n ≤ a.size) : listTo a n l h = a.toList.take n ++ l := by
  induction n generalizing l with
  | zero => simp [listTo]
  | succ k ih =>
    have hk : k < a.toList.length := h
    rw [listTo, ih, List.take_succ_eq_append_getElem hk, List.append_assoc]
    rfl

theorem toL_eq : @Array.toList = @toL := by
  funext α a
  rw [toL, listTo_eq, List.append_nil]
  exact (List.take_length (l := a.toList)).symm

theorem mk_eq : @Array.mk = @ofList := ImplK.ofList_eq

/-- The constructor as a function. The front `.kernel` replaces definitions only. -/
@[reducible] def consA (l : List α) : Array α := Array.mk l

theorem mk_toL (a : Array α) : Array.mk (toL a) = a := by rw [← toL_eq]

/-- A match on an array. -/
def casesA {motive : Array α → Sort v} (a : Array α) (k : (l : List α) → motive ⟨l⟩) : motive a := mk_toL a ▸ k (toL a)

theorem rec_mk {β : Type u} {γ : Type v} {motive : β → Sort w} {mk : γ → β} (k : (c : γ) → motive (mk c)) {c : γ} {d : γ} (h : c = d) (e : mk c = mk d) :
    (e ▸ k c : motive (mk d)) = k d := by cases h; rfl

theorem casesA_eq : @Array.casesOn = @casesA := by
  funext α motive a k
  obtain ⟨l⟩ := a
  have h : toL (⟨l⟩ : Array α) = l := by rw [← toL_eq]
  exact (rec_mk (mk := Array.mk) k h (mk_toL ⟨l⟩)).symm

/-! ## Byte arrays -/

/-- The first `n` bytes of `b`, in front of `l`. -/
def bytesTo (b : ByteArray) (n : Nat) (l : List UInt8) : List UInt8 := match n with
  | 0 => l
  | k + 1 => bytesTo b k (b.get! k :: l)

def pushAllB (b : ByteArray) (l : List UInt8) : ByteArray := match l with
  | [] => b
  | x :: t => pushAllB (b.push x) t

/-- `ByteArray.data`. -/
@[noinline] def dataB (b : ByteArray) : Array UInt8 := ofList (bytesTo b b.size .nil)
/-- `ByteArray.mk`. -/
@[noinline] def mkB (a : Array UInt8) : ByteArray := pushAllB (ByteArray.emptyWithCapacity (nat_lit 0)) (toL a)

theorem bytesTo_eq (b : ByteArray) (n : Nat) (l : List UInt8) (h : n ≤ b.size) : bytesTo b n l = b.data.toList.take n ++ l := by
  induction n generalizing l with
  | zero => simp [bytesTo]
  | succ k ih =>
    have hk : k < b.data.toList.length := h
    rw [bytesTo, ih _ (Nat.le_of_succ_le h), List.take_succ_eq_append_getElem hk, List.append_assoc]
    have : b.get! k = b.data.toList[k] := getElem!_pos b.data k h
    rw [this]; rfl

theorem pushAllB_eq (l : List UInt8) (b : ByteArray) : (pushAllB b l).data.toList = b.data.toList ++ l := by
  induction l generalizing b with
  | nil => simp [pushAllB]
  | cons x l ih => simp [pushAllB, ih, ByteArray.push]

theorem dataB_eq : @ByteArray.data = @dataB := by
  funext b
  rw [dataB, bytesTo_eq b _ _ (Nat.le_refl _), List.append_nil, ← ImplK.ofList_eq]
  exact congrArg Array.mk (List.take_length (l := b.data.toList)).symm
theorem mkB_eq : @ByteArray.mk = @mkB := by
  funext a
  apply ByteArray.ext; apply Array.ext'
  rw [mkB, pushAllB_eq, ← toL_eq]
  rfl

/-- The constructor as a function. -/
@[reducible] def consB (a : Array UInt8) : ByteArray := ByteArray.mk a

theorem mkB_dataB (b : ByteArray) : ByteArray.mk (dataB b) = b := by rw [← dataB_eq]

/-- A match on a byte array. -/
def casesB {motive : ByteArray → Sort v} (b : ByteArray) (k : (a : Array UInt8) → motive ⟨a⟩) : motive b := mkB_dataB b ▸ k (dataB b)

theorem casesB_eq : @ByteArray.casesOn = @casesB := by
  funext motive b k
  obtain ⟨a⟩ := b
  have h : dataB ⟨a⟩ = a := by rw [← dataB_eq]
  exact (rec_mk (mk := ByteArray.mk) k h (mkB_dataB ⟨a⟩)).symm

end Middle.Inline.Arr.ImplO
