/-!
# String literals

A string is a structure with a byte array and a proof. The code of a literal is its bytes, seven in one number: `litB b n k` adds the `k` lowest bytes of
`n` to `b`. **`lits_eq`**: the numbers `litNs` of a string give its bytes.
-/

namespace Middle.Inline.Arr.ImplS

/-- `b` with the `k` lowest bytes of `n`, the lowest first. -/
@[noinline] def litB (b : ByteArray) (n k : Nat) : ByteArray := match k with
  | 0 => b
  | k + 1 => litB (b.push (UInt8.ofNat n)) (n / 256) k

/-- The number with these bytes, the lowest first. -/
def numOf : List UInt8 → Nat
  | [] => 0
  | x :: l => x.toNat + 256 * numOf l

/-- The bytes in parts of at most seven, each as a number with its length. `fuel` is the number of the parts. -/
def parts : Nat → List UInt8 → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, l => match l with
    | [] => []
    | x :: t => (numOf ((x :: t).take 7), ((x :: t).take 7).length) :: parts fuel ((x :: t).drop 7)

/-- The numbers of a literal. -/
def litNs (s : String) : List (Nat × Nat) := parts s.toByteArray.size s.toByteArray.data.toList

theorem litB_eq (l : List UInt8) (b : ByteArray) : (litB b (numOf l) l.length).data.toList = b.data.toList ++ l := by
  induction l generalizing b with
  | nil => simp [litB]
  | cons x l ih =>
    have h1 : UInt8.ofNat (numOf (x :: l)) = x := by
      apply UInt8.toNat_inj.1
      have := x.toNat_lt
      simp only [numOf, UInt8.toNat_ofNat']
      omega
    have h2 : numOf (x :: l) / 256 = numOf l := by
      have := x.toNat_lt
      simp only [numOf]
      omega
    rw [List.length_cons, litB, h1, h2, ih]
    simp [ByteArray.push]

theorem parts_eq (fuel : Nat) (l : List UInt8) (h : l.length ≤ fuel) (b : ByteArray) :
    ((parts fuel l).foldl (fun b q => litB b q.1 q.2) b).data.toList = b.data.toList ++ l := by
  induction fuel generalizing l b with
  | zero => simp [parts, List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | succ fuel ih => cases l with
    | nil => simp [parts]
    | cons x t =>
      rw [parts, List.foldl_cons, ih _ (by simp only [List.length_drop, List.length_cons] at h ⊢; omega), litB_eq, List.append_assoc,
        List.take_append_drop]

/-- **The code of a literal gives its bytes.** -/
theorem lits_eq (s : String) : (litNs s).foldl (fun b q => litB b q.1 q.2) (ByteArray.emptyWithCapacity 0) = s.toByteArray := by
  apply ByteArray.ext; apply Array.ext'
  exact parts_eq s.toByteArray.size s.toByteArray.data.toList (Nat.le_refl _) _

end Middle.Inline.Arr.ImplS
