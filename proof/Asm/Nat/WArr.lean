import Asm.Nat.WordArr

/-!
# Arrays of `n` machine words, for every `n`

`WArr n` is the type of arrays of `n` words of 64 bits: a number whose limb `n` is the top one and is 1 (`packW` of `WordArr.lean`). A structure
with one relevant field is that field in the compiled program, so an array is one number at run time, and its words lie one after the
other in memory. `ofFn`, `get_ofFn` and `ext` say that `WArr n` is the type of `n` words.

The cost: `get` shifts a number of `n + 1` limbs, so it is linear in `n`, as is `set`; `ofFn` is quadratic.
-/

namespace AsmNat

/-- **An array of `n` words.** -/
structure WArr (n : Nat) where
  val : Nat
  ok : val >>> (64 * n) = 1

namespace WArr

variable {n : Nat}

theorem word_lt (w : UInt64) : w.toNat < 18446744073709551616 := w.toNat_lt

theorem shift_succ (x n : Nat) : x >>> (64 * (n + 1)) = (x / 18446744073709551616) >>> (64 * n) := by
  rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 64]

def nil : WArr 0 := ⟨1, rfl⟩

/-- The array with the word `w` before those of `a`. -/
def cons (w : UInt64) (a : WArr n) : WArr (n + 1) :=
  ⟨w.toNat + 18446744073709551616 * a.val, by
    have := word_lt w
    rw [shift_succ, show (w.toNat + 18446744073709551616 * a.val) / 18446744073709551616 = a.val by omega]
    exact a.ok⟩

/-- The word `i`. -/
def get (a : WArr n) (i : Nat) : UInt64 := UInt64.ofNat (a.val >>> (64 * i))

/-- The array without its first word. -/
def tail (a : WArr (n + 1)) : WArr n :=
  ⟨a.val / 18446744073709551616, by rw [← shift_succ]; exact a.ok⟩

/-- The array with `w` at the place `i`; `a` itself if there is no such place. -/
def set : {n : Nat} → WArr n → Nat → UInt64 → WArr n
  | 0, a, _, _ => a
  | _ + 1, a, 0, w => cons w a.tail
  | _ + 1, a, i + 1, w => cons (a.get 0) (a.tail.set i w)

/-- The array of the words `f i, …, f (i + n - 1)`. -/
def ofFnFrom (f : Nat → UInt64) : (n i : Nat) → WArr n
  | 0, _ => nil
  | n + 1, i => cons (f i) (ofFnFrom f n (i + 1))

/-- The array of the words `f 0, …, f (n - 1)`. -/
def ofFn (n : Nat) (f : Nat → UInt64) : WArr n := ofFnFrom f n 0

/-- The number `x` as an array, and the array of zeros if it is none. -/
def ofNat (n x : Nat) : WArr n := if h : x >>> (64 * n) = 1 then ⟨x, h⟩ else ofFn n fun _ => 0

/-! ## The laws -/

theorem eq_of_val : ∀ {a b : WArr n}, a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem get_zero (a : WArr n) : (a.get 0).toNat = a.val % 18446744073709551616 := UInt64.toNat_ofNat'

theorem get_cons_zero (w : UInt64) (a : WArr n) : (cons w a).get 0 = w := by
  have := word_lt w
  apply UInt64.toNat_inj.mp
  rw [get_zero]
  show (w.toNat + 18446744073709551616 * a.val) % 18446744073709551616 = w.toNat
  omega

theorem get_succ (a : WArr (n + 1)) (i : Nat) : a.get (i + 1) = a.tail.get i := by
  unfold get tail
  rw [shift_succ]

theorem tail_cons (w : UInt64) (a : WArr n) : (cons w a).tail = a := by
  have := word_lt w
  refine eq_of_val ?_
  show (w.toNat + 18446744073709551616 * a.val) / 18446744073709551616 = a.val
  omega

theorem get_cons_succ (w : UInt64) (a : WArr n) (i : Nat) : (cons w a).get (i + 1) = a.get i := by
  rw [get_succ, tail_cons]

/-- **Arrays with the same words are equal.** -/
theorem ext : ∀ {n : Nat} {a b : WArr n}, (∀ i < n, a.get i = b.get i) → a = b
  | 0, ⟨x, hx⟩, ⟨y, hy⟩, _ => by
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at hx hy
    subst hx; subst hy; rfl
  | n + 1, a, b, h => by
    have h0 : a.val % 18446744073709551616 = b.val % 18446744073709551616 := by
      rw [← get_zero, ← get_zero, h 0 (Nat.succ_pos n)]
    have ht : a.tail = b.tail := ext fun i hi => by rw [← get_succ, ← get_succ]; exact h (i + 1) (Nat.succ_lt_succ hi)
    have ht : a.val / 18446744073709551616 = b.val / 18446744073709551616 := congrArg WArr.val ht
    exact eq_of_val (by omega)

theorem get_ofFnFrom (f : Nat → UInt64) : ∀ (n i j : Nat), j < n → (ofFnFrom f n i).get j = f (i + j)
  | _ + 1, _, 0, _ => get_cons_zero _ _
  | n + 1, i, j + 1, h => by
    rw [ofFnFrom, get_cons_succ, get_ofFnFrom f n (i + 1) j (Nat.lt_of_succ_lt_succ h)]
    congr 1; omega

/-- **The words of `ofFn n f` are those of `f`.** -/
theorem get_ofFn {f : Nat → UInt64} {i : Nat} (h : i < n) : (ofFn n f).get i = f i := by
  rw [ofFn, get_ofFnFrom f n 0 i h, Nat.zero_add]

/-- An array is the array of its words. -/
theorem ofFn_get (a : WArr n) : ofFn n a.get = a := ext fun _ h => get_ofFn h

/-- **An update changes one word.** -/
theorem get_set : ∀ {n : Nat} (a : WArr n) (i j : Nat) (w : UInt64), j < n →
    (a.set i w).get j = if j = i then w else a.get j
  | _ + 1, a, 0, 0, w, _ => by rw [set, get_cons_zero]; rfl
  | _ + 1, a, 0, j + 1, w, _ => by rw [set, get_cons_succ, get_succ]; simp
  | _ + 1, a, i + 1, 0, w, _ => by rw [set, get_cons_zero]; simp
  | _ + 1, a, i + 1, j + 1, w, h => by
    rw [set, get_cons_succ, get_set a.tail i j w (Nat.lt_of_succ_lt_succ h), get_succ]
    simp

/-- An array with its words in a list is the number `packW` of them. -/
theorem val_eq_packW : ∀ {n : Nat} (a : WArr n), a.val = WordArr.packW ((List.range n).map a.get)
  | 0, ⟨x, hx⟩ => by simpa [WordArr.packW] using hx
  | n + 1, a => by
    have h := val_eq_packW a.tail
    have h0 := get_zero a
    have e : (List.range (n + 1)).map a.get = a.get 0 :: (List.range n).map a.tail.get := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun i _ => get_succ a i
    rw [e, WordArr.packW, ← h, h0]
    show a.val = a.val % 18446744073709551616 + 2 ^ 64 * (a.val / 18446744073709551616)
    omega

end WArr

end AsmNat
