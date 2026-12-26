import Std.Data.HashMap.Lemmas

/-!
# Association-list maps for the eraser's traversal state

`Erasure.AssocMap α β` is a finite map stored as a list of bindings, newest first. Lookup and
insertion use only `BEq α`. On `Name` and `Kername` the kernel evaluates `BEq`, so it evaluates
the traversal on a concrete input. The kernel does not evaluate `Std.HashMap` operations: their
bucket index is a `USize`, whose width `System.Platform.numBits` is opaque, and the `Hashable Name`
instance calls the opaque `mixHash`.

The lemmas below carry the names and statements of the `Std.HashMap` lemmas that the proofs use.
-/

namespace Erasure

/-- A finite map as a list of bindings, newest first; a lookup returns the newest binding of a
key. -/
structure AssocMap (α β : Type) where
  /-- The bindings, newest first, shadowed ones included. -/
  bindings : List (α × β) := []

namespace AssocMap

variable {α β : Type}

instance : Inhabited (AssocMap α β) := ⟨⟨[]⟩⟩
instance : EmptyCollection (AssocMap α β) := ⟨⟨[]⟩⟩

variable [BEq α]

/-- Adds the binding `k ↦ v`, which shadows older bindings of keys `== k`. -/
def insert (m : AssocMap α β) (k : α) (v : β) : AssocMap α β := ⟨(k, v) :: m.bindings⟩

/-- The newest binding of a key `== a`, by structural recursion on the bindings. -/
def lookup (a : α) : List (α × β) → Option β
  | [] => none
  | (k, v) :: l => if k == a then some v else lookup a l

/-- The value of the newest binding of `a`. -/
def get? (m : AssocMap α β) (a : α) : Option β := lookup a m.bindings

/-- Whether `a` is bound. -/
def contains (m : AssocMap α β) (a : α) : Bool := (m.get? a).isSome

/-- The value of `a`, or `fallback`. -/
def getD (m : AssocMap α β) (a : α) (fallback : β) : β := (m.get? a).getD fallback

/-- The bindings that are not shadowed, newest first. -/
def toList (m : AssocMap α β) : List (α × β) :=
  m.bindings.foldr (fun p acc => p :: acc.filter (fun q => !(q.1 == p.1))) []

/-- Folds `f` over the bindings that are not shadowed (`toList`), newest first. -/
def fold {γ : Type} (m : AssocMap α β) (f : γ → α → β → γ) (init : γ) : γ :=
  m.toList.foldl (fun acc p => f acc p.1 p.2) init

/-- The map of a list of bindings, inserted from left to right: a later binding shadows an
earlier one, as in `Std.HashMap.ofList`. -/
def ofList (l : List (α × β)) : AssocMap α β := l.foldl (fun m p => m.insert p.1 p.2) ∅

instance : Membership α (AssocMap α β) := ⟨fun m a => m.contains a = true⟩

instance (m : AssocMap α β) (a : α) : Decidable (a ∈ m) :=
  inferInstanceAs (Decidable (m.contains a = true))

instance : GetElem? (AssocMap α β) α β (fun m a => a ∈ m) where
  getElem m a h := (m.get? a).get (by simpa [Membership.mem, contains] using h)
  getElem? m a := m.get? a
  getElem! m a := match m.get? a with
    | some v => v
    | none => outOfBounds

@[simp] theorem get?_eq_getElem? {m : AssocMap α β} {a : α} : m.get? a = m[a]? := rfl

@[simp] theorem getElem?_empty {a : α} : (∅ : AssocMap α β)[a]? = none := rfl

@[simp] theorem getD_empty {a : α} {fallback : β} : (∅ : AssocMap α β).getD a fallback = fallback := rfl

@[simp] theorem contains_empty {a : α} : (∅ : AssocMap α β).contains a = false := rfl

theorem getElem?_insert {m : AssocMap α β} {k a : α} {v : β} :
    (m.insert k v)[a]? = if k == a then some v else m[a]? := rfl

@[simp] theorem getElem?_insert_self [ReflBEq α] {m : AssocMap α β} {k : α} {v : β} :
    (m.insert k v)[k]? = some v := by
  simp [getElem?_insert]

@[simp] theorem getElem!_insert_self [ReflBEq α] [Inhabited β] {m : AssocMap α β} {k : α} {v : β} :
    (m.insert k v)[k]! = v := by
  show (match (m.insert k v).get? k with | some v => v | none => outOfBounds) = v
  rw [get?_eq_getElem?, getElem?_insert_self]

@[simp] theorem contains_eq_isSome_getElem? {m : AssocMap α β} {a : α} : m.contains a = m[a]?.isSome :=
  rfl

@[simp] theorem contains_insert {m : AssocMap α β} {k a : α} {v : β} :
    (m.insert k v).contains a = (k == a || m.contains a) := by
  rw [contains_eq_isSome_getElem?, contains_eq_isSome_getElem?, getElem?_insert]
  cases k == a <;> rfl

@[simp] theorem contains_iff_mem {m : AssocMap α β} {a : α} : m.contains a ↔ a ∈ m := Iff.rfl

theorem mem_iff_isSome_getElem? {m : AssocMap α β} {a : α} : a ∈ m ↔ m[a]?.isSome := Iff.rfl

omit [BEq α] in
@[simp] theorem ofList_singleton [BEq α] {k : α} {v : β} : ofList [⟨k, v⟩] = (∅ : AssocMap α β).insert k v := rfl

theorem lookup_append {a : α} (r s : List (α × β)) :
    lookup a (r ++ s) = match lookup a r with | some w => some w | none => lookup a s := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    obtain ⟨k', v'⟩ := q
    simp only [List.cons_append, lookup]
    split <;> simp_all

theorem lookup_foldl_insert {a : α} (l : List (α × β)) (m : AssocMap α β) :
    (l.foldl (fun m p => m.insert p.1 p.2) m).get? a =
      match lookup a l.reverse with
      | some v => some v
      | none => m.get? a := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, lookup_append]
    obtain ⟨k, v⟩ := p
    cases lookup a l.reverse with
    | some w => rfl
    | none =>
      show lookup a ((k, v) :: m.bindings) = match lookup a [(k, v)] with
        | some v => some v | none => lookup a m.bindings
      simp only [lookup]
      split <;> rfl

theorem getElem?_ofList_of_contains_eq_false [PartialEquivBEq α] {l : List (α × β)} {k : α}
    (contains_eq_false : (l.map Prod.fst).contains k = false) : (ofList l)[k]? = none := by
  rw [← get?_eq_getElem?, ofList, lookup_foldl_insert]
  have : lookup k l.reverse = none := by
    have h : ∀ r : List (α × β), (r.map Prod.fst).contains k = false → lookup k r = none := by
      intro r hr
      induction r with
      | nil => rfl
      | cons q r ih =>
        obtain ⟨k', v'⟩ := q
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hr
        simp only [lookup]
        have : (k' == k) = false := by
          cases h : k' == k
          · rfl
          · exact absurd (BEq.symm h) (by simp [hr.1])
        rw [this]; exact ih hr.2
    exact h _ (by simpa [List.map_reverse] using contains_eq_false)
  rw [this]; rfl

theorem lookup_of_mem [EquivBEq α] {k k' : α} {v : β} (k_beq : k == k') :
    ∀ {r : List (α × β)}, r.Pairwise (fun a b => (a.1 == b.1) = false) → (k, v) ∈ r →
      lookup k' r = some v
  | [], _, mem => absurd mem List.not_mem_nil
  | (k₁, v₁) :: r, hd, mem => by
    rw [List.pairwise_cons] at hd
    simp only [lookup]
    rcases List.mem_cons.mp mem with h | h
    · cases h; simp [k_beq]
    · have h₁ : (k₁ == k) = false := hd.1 _ h
      have : (k₁ == k') = false := by
        cases h' : k₁ == k'
        · rfl
        · exact absurd (BEq.trans h' (BEq.symm k_beq)) (by simp [h₁])
      rw [this]
      exact lookup_of_mem k_beq hd.2 h

theorem getElem?_ofList_of_mem [EquivBEq α] {l : List (α × β)} {k k' : α} (k_beq : k == k')
    {v : β} (distinct : l.Pairwise (fun a b => (a.1 == b.1) = false)) (mem : ⟨k, v⟩ ∈ l) :
    (ofList l)[k']? = some v := by
  rw [← get?_eq_getElem?, ofList, lookup_foldl_insert,
    lookup_of_mem k_beq (List.pairwise_reverse.mpr (distinct.imp fun {a b} h => by
      cases h' : (b.1 == a.1)
      · rfl
      · exact absurd (BEq.symm h') (by simp [h]))) (List.mem_reverse.mpr mem)]

end AssocMap

end Erasure
