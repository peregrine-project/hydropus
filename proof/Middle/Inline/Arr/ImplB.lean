import Middle.Inline.Arr.ImplK
import Middle.Inline.Arr.ImplW

/-!
# The operations on byte arrays with code on lists, equal to those of Lean

A byte array is a structure with an array of `UInt8`. The builtins store a byte modulo 256, for any number that the program passes. So `push` and `set`
reduce the byte; for a `UInt8` this changes nothing, and the relation of the interface needs no bound on a number.

`beq` is the comparison as a number. `ByteArray.decEq` is ordinary code over it, with a proof in each case.
-/

namespace Middle.Inline.Arr.ImplB

open ImplK (lsnoc llen lset lsnoc_eq llen_eq lset_eq)
open Impl (ldrop ldrop_eq lgetD_eq)

universe u
variable {α : Type u}

/-! ## The functions on lists -/

def lapp (l l' : List α) : List α := match l with
  | [] => l'
  | x :: t => x :: lapp t l'

def ltake (n : Nat) (l : List α) : List α := match n with
  | 0 => []
  | k + 1 => match l with | [] => l | x :: t => x :: ltake k t

/-- 1 if the lists of bytes are equal, 0 if not. -/
def leq (l l' : List UInt8) : Nat := match l with
  | [] => match l' with | [] => nat_lit 1 | _ :: _ => nat_lit 0
  | x :: t => match l' with
    | [] => nat_lit 0
    | y :: t' => match Nat.beq x.toNat y.toNat with | false => nat_lit 0 | true => leq t t'

theorem lapp_eq (l l' : List α) : lapp l l' = l ++ l' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [lapp, ih]

theorem ltake_eq (n : Nat) (l : List α) : ltake n l = l.take n := by
  induction n generalizing l with
  | zero => simp [ltake]
  | succ n ih => cases l <;> simp [ltake, ih]

theorem leq_eq (l l' : List UInt8) : leq l l' = if l = l' then 1 else 0 := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [leq]
  | cons x l ih => cases l' with
    | nil => simp [leq]
    | cons y l' =>
      simp only [leq]
      cases h : Nat.beq x.toNat y.toNat with
      | false =>
        have : x ≠ y := fun e => by subst e; simp at h
        simp [this]
      | true =>
        have : x = y := UInt8.toNat_inj.1 (Nat.eq_of_beq_eq_true h)
        simp [this, ih]

/-! ## The operations -/

/-- The byte again, from its number: the code takes the remainder by 256. It is `ImplW.ofNat8` and not `UInt8.ofNat`, because the front `.kernel` replaces
the latter, and a function with a replaced constant is a copy with other code. -/
@[noinline] def red (x : UInt8) : UInt8 := ImplW.ofNat8 x.toNat
theorem red_eq (x : UInt8) : red x = x := by rw [red, ← ImplW.ofNat8_eq]; simp

@[noinline] def size (a : ByteArray) : Nat := match a with | ⟨⟨l⟩⟩ => llen l
@[noinline] def getB (a : ByteArray) (n : Nat) : UInt8 := match a with 
  | ⟨⟨l⟩⟩ => match ldrop n l with | [] => ImplW.ofNat8 (nat_lit 0) | x :: _ => x
@[noinline] def push (a : ByteArray) (x : UInt8) : ByteArray := match a with | ⟨⟨l⟩⟩ => ⟨⟨lsnoc l (red x)⟩⟩
@[noinline] def setB (a : ByteArray) (n : Nat) (x : UInt8) : ByteArray := match a with | ⟨⟨l⟩⟩ => ⟨⟨lset (red x) n l⟩⟩
@[noinline] def empty (_c : Nat) : ByteArray := ⟨⟨[]⟩⟩
@[noinline] def append (a b : ByteArray) : ByteArray := match a, b with | ⟨⟨l⟩⟩, ⟨⟨l'⟩⟩ => ⟨⟨lapp l l'⟩⟩
@[noinline] def extract (a : ByteArray) (i j : Nat) : ByteArray := match a with | ⟨⟨l⟩⟩ => ⟨⟨ltake (Nat.sub j i) (ldrop i l)⟩⟩
@[noinline] def beq (a b : ByteArray) : Nat := match a, b with | ⟨⟨l⟩⟩, ⟨⟨l'⟩⟩ => leq l l'

theorem size_eq : @ByteArray.size = @size := by
  funext a; obtain ⟨⟨l⟩⟩ := a; simp [size, llen_eq, ByteArray.size]
theorem getB_eq : @ByteArray.get! = @getB := by
  funext a n; obtain ⟨⟨l⟩⟩ := a
  have h : getB ⟨⟨l⟩⟩ n = l.getD n (ImplW.ofNat8 (nat_lit 0)) := by
    rw [getB, ← lgetD_eq]; cases ldrop n l <;> rfl
  rw [h]; simp [ByteArray.get!]; rfl
theorem push_eq : @ByteArray.push = @push := by
  funext a x; obtain ⟨⟨l⟩⟩ := a; simp [push, lsnoc_eq, red_eq, ByteArray.push]
theorem setB_eq : @ByteArray.set! = @setB := by
  funext a n x; obtain ⟨⟨l⟩⟩ := a; simp [setB, lset_eq, red_eq, ByteArray.set!]
theorem empty_eq : @ByteArray.emptyWithCapacity = @empty := rfl
theorem append_eq : @ByteArray.append = @append := by
  funext a b; obtain ⟨⟨l⟩⟩ := a; obtain ⟨⟨l'⟩⟩ := b
  apply ByteArray.ext; apply Array.ext'
  simp [append, lapp_eq]
theorem extract_eq : @ByteArray.extract = @extract := by
  funext a i j; obtain ⟨⟨l⟩⟩ := a
  apply ByteArray.ext; apply Array.ext'
  simp [extract, ltake_eq, ldrop_eq, List.extract_eq_take_drop]

theorem beq_eq (a b : ByteArray) : beq a b = if a = b then 1 else 0 := by
  obtain ⟨⟨l⟩⟩ := a; obtain ⟨⟨l'⟩⟩ := b
  simp [beq, leq_eq]

theorem eq_of_beq {a b : ByteArray} (h : Nat.beq (beq a b) (nat_lit 1) = true) : a = b := by
  have := Nat.eq_of_beq_eq_true h
  rw [beq_eq] at this
  split at this
  · assumption
  · cases this
theorem ne_of_beq {a b : ByteArray} (h : Nat.beq (beq a b) (nat_lit 1) = false) : a ≠ b := by
  rintro rfl
  rw [beq_eq] at h
  simp at h

def decEq (a b : ByteArray) : Decidable (a = b) :=
  match h : Nat.beq (beq a b) (nat_lit 1) with
  | true => isTrue (eq_of_beq h)
  | false => isFalse (ne_of_beq h)
theorem decEq_eq : @ByteArray.decEq = @decEq := by
  funext a b; exact Subsingleton.elim _ _

/-! ## Ordinary code over the operations -/

@[noinline] def get (a : ByteArray) (i : Nat) (_h : i < a.size) : UInt8 := getB a i
@[noinline] def uget (a : ByteArray) (i : USize) (_h : i.toNat < a.size) : UInt8 := getB a i.toNat
@[noinline] def set (a : ByteArray) (i : Nat) (x : UInt8) (_h : i < a.size) : ByteArray := setB a i x
@[noinline] def uset (a : ByteArray) (i : USize) (x : UInt8) (_h : i.toNat < a.size) : ByteArray := setB a i.toNat x

theorem get_eq : @ByteArray.get = @get := by
  funext a i h
  rw [get, ← getB_eq]
  exact (getElem!_pos a.data i h).symm
theorem uget_eq : @ByteArray.uget = @uget := by
  funext a i h
  rw [uget, ← getB_eq]
  exact (getElem!_pos a.data i.toNat h).symm
theorem set_eq : @ByteArray.set = @set := by
  funext a i x h
  rw [set, ← setB_eq]
  exact congrArg ByteArray.mk (by simp only [Array.set!, Array.setIfInBounds]; exact (dite_eq_left h).symm)
theorem uset_eq : @ByteArray.uset = @uset := by
  funext a i x h
  rw [uset, ← setB_eq]
  exact congrArg ByteArray.mk (by simp only [Array.set!, Array.setIfInBounds, Array.uset]; exact (dite_eq_left h).symm)

/-- A copy to the end of `dst` is `append`, which changes `dst` in place if it has one owner. `n - (n - k)` is the smaller one of `n` and `k`. -/
@[noinline] def copySlice (src : ByteArray) (i : Nat) (dst : ByteArray) (j n : Nat) (_exact : Bool) : ByteArray :=
  match Nat.ble (size dst) j with
  | true => append dst (extract src i (Nat.add i n))
  | false => append (append (extract dst (nat_lit 0) j) (extract src i (Nat.add i n)))
      (extract dst (Nat.add j (Nat.sub n (Nat.sub n (Nat.sub (size src) i)))) (size dst))

theorem copySlice_eq : @ByteArray.copySlice = @copySlice := by
  funext src i dst j n b
  obtain ⟨⟨l⟩⟩ := src; obtain ⟨⟨l'⟩⟩ := dst
  have h (a b c : Nat) : a + (b - (b - c)) = a + min b c := by omega
  unfold copySlice
  simp only [← append_eq, ← extract_eq, ← size_eq]
  apply ByteArray.ext; apply Array.ext'
  cases hj : Nat.ble (ByteArray.size ⟨⟨l'⟩⟩) j with
  | true =>
    have hj : l'.length ≤ j := Nat.le_of_ble_eq_true hj
    simp [ByteArray.copySlice, List.extract_eq_take_drop, List.take_of_length_le hj, show l'.length - (j + min n (l.length - i)) = 0 by omega]
  | false =>
    simp [ByteArray.copySlice, List.extract_eq_take_drop, ByteArray.size, h]

end Middle.Inline.Arr.ImplB
