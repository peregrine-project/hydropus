import Middle.E2E.RealCodeAddRun
import Middle.E2E.EvalSteps

/-!
# The bytes of a memory as a binary tree

A memory keeps its bytes in an extensional hash map. As a term its table of buckets is a list as long as the table, and evaluation inside Lean
exceeds the recursion depth when the table has 512 buckets. `ofTree t` is the map of a binary tree, whose paths are the binary digits of the
addresses, so its depth is the number of digits. `insert` and `getD` on `ofTree t` are operations on the tree (`insert_ofTree`, `getD_ofTree`).
-/

set_option autoImplicit false

namespace EvalSteps

universe u
variable {β : Type u}

/-- A binary tree with values at the nodes; the path to the value at `k` are the binary digits of `k`, the last digit first. -/
inductive Tree (β : Type u) where
  | nil
  | node (v : Option β) (l r : Tree β)

namespace Tree

def val : Tree β → Option β
  | nil => none
  | node v _ _ => v
def left : Tree β → Tree β
  | nil => nil
  | node _ l _ => l
def right : Tree β → Tree β
  | nil => nil
  | node _ _ r => r

/-- The value at `k`, for `k < 2 ^ n`. -/
def get : Nat → Nat → Tree β → Option β
  | 0, _, t => t.val
  | n + 1, k, t => if k = 0 then t.val else if k % 2 = 0 then get n (k / 2) t.left else get n (k / 2) t.right

/-- The tree with the value `v` at `k`, for `k < 2 ^ n`. -/
def ins : Nat → Nat → β → Tree β → Tree β
  | 0, _, v, t => node (some v) t.left t.right
  | n + 1, k, v, t =>
    if k = 0 then node (some v) t.left t.right
    else if k % 2 = 0 then node t.val (ins n (k / 2) v t.left) t.right
    else node t.val t.left (ins n (k / 2) v t.right)

theorem get_ins (v : β) : ∀ (n k a : Nat) (t : Tree β), k < 2 ^ n → a < 2 ^ n →
    (t.ins n k v).get n a = if k = a then some v else t.get n a
  | 0, k, a, t, hk, ha => by
    obtain rfl : k = 0 := by omega
    obtain rfl : a = 0 := by omega
    simp [get, ins, val]
  | n + 1, k, a, t, hk, ha => by
    have hk2 : k / 2 < 2 ^ n := by omega
    have ha2 : a / 2 < 2 ^ n := by omega
    have ih := fun t => get_ins v n (k / 2) (a / 2) t hk2 ha2
    unfold get ins
    by_cases hk0 : k = 0 <;> by_cases ha0 : a = 0 <;> by_cases hk1 : k % 2 = 0 <;> by_cases ha1 : a % 2 = 0 <;>
      simp only [hk0, ha0, hk1, ha1, ite_true, ite_false, val, left, right, ih] <;> grind

end Tree

/-- One entry of the tree, added to a map. -/
def addEntry (t : Tree β) (m : Std.ExtHashMap UInt64 β) (a : Nat) : Std.ExtHashMap UInt64 β :=
  match t.get 64 a with
  | some v => m.insert (UInt64.ofNat a) v
  | none => m

theorem foldl_addEntry (t : Tree β) (k : UInt64) : ∀ n ≤ 2 ^ 64,
    ((List.range n).foldl (addEntry t) ∅)[k]? = if k.toNat < n then t.get 64 k.toNat else none
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := foldl_addEntry t k n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, addEntry]
    have hk : (UInt64.ofNat n = k) ↔ k.toNat = n := by
      constructor
      · rintro rfl; exact UInt64.toNat_ofNat_of_lt' (by simpa using hn)
      · rintro rfl; simp
    split <;> rename_i h
    · rw [Std.ExtHashMap.getElem?_insert, ih]
      by_cases e : k.toNat = n
      · subst e; simp [h]
      · have e' : ¬ UInt64.ofNat n = k := fun c => e (hk.1 c)
        simp only [beq_iff_eq, e', ite_false]
        grind
    · rw [ih]; grind

theorem exists_map (t : Tree β) : ∃ m : Std.ExtHashMap UInt64 β, ∀ k : UInt64, m[k]? = t.get 64 k.toNat :=
  ⟨_, fun k => by rw [foldl_addEntry t k _ le_rfl, ite_eq_left k.toNat_lt]⟩

/-- The map of a tree. It is given by choice, so that no evaluation unfolds it. -/
noncomputable def ofTree (t : Tree β) : Std.ExtHashMap UInt64 β := (exists_map t).choose

theorem getElem?_ofTree (t : Tree β) (k : UInt64) : (ofTree t)[k]? = t.get 64 k.toNat := (exists_map t).choose_spec k

theorem empty_eq : (∅ : Std.ExtHashMap UInt64 β) = ofTree .nil :=
  Std.ExtHashMap.ext_getElem? fun k => by
    rw [getElem?_ofTree, Std.ExtHashMap.getElem?_empty]
    exact (get_nil 64 _).symm
where
  get_nil : ∀ n k, (Tree.nil : Tree β).get n k = none
    | 0, _ => rfl
    | n + 1, k => by simp [Tree.get, Tree.val, Tree.left, Tree.right, get_nil n]

theorem insert_ofTree (t : Tree β) (k : UInt64) (v : β) : (ofTree t).insert k v = ofTree (t.ins 64 k.toNat v) :=
  Std.ExtHashMap.ext_getElem? fun a => by
    rw [getElem?_ofTree, Std.ExtHashMap.getElem?_insert, getElem?_ofTree, Tree.get_ins v 64 _ _ t k.toNat_lt a.toNat_lt]
    simp [UInt64.toNat_inj]

theorem getD_ofTree (t : Tree β) (k : UInt64) (d : β) : (ofTree t).getD k d = (t.get 64 k.toNat).getD d := by
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, getElem?_ofTree]

steps_by_rules ofTree Std.ExtHashMap.insert Std.ExtHashMap.getD

end EvalSteps
