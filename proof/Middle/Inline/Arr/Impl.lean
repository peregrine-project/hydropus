/-!
# The array functions with code on lists, equal to those of Lean

Lean's compiler has no code for the functions on arrays: they are externals of its runtime. Here is code for each function of pure-veir's table of array
functions, on the list of the elements, **with a theorem that the function is equal to Lean's**. The front compiles a program with these functions in place
of Lean's; the back links them to pure-veir's builtins, and `linkA` (`Table.lean`) checks that the compiled code is the one of the table.

The functions on lists read their number and their list. `lgetI` has a proof that its index is in bounds, which compiled code does not have; out of
bounds the compiled code calls itself and does not return, as the builtin.
-/

namespace Middle.Inline.Arr.Impl

universe u
variable {α : Type u}

/-! ## The functions on lists -/

def lsnoc : List α → α → List α
  | [], x => [x]
  | y :: l, x => y :: lsnoc l x

def llen : List α → Nat
  | [] => 0
  | _ :: l => Nat.succ (llen l)

/-- The list without its first elements. A read is `ldrop` and a match on the list: the front `.kernel` accepts a match on a number only if the type of
the result is known, and not if it is the variable `α` (`casesB`). -/
def ldrop (n : Nat) (l : List α) : List α := match n with
  | 0 => l
  | k + 1 => match l with | [] => l | _ :: t => ldrop k t

def lgetI (n : Nat) (l : List α) (h : n < llen l) : α :=
  match n, l, h with
  | 0, .nil, h => lgetI 0 .nil h
  | 0, x :: _, _ => x
  | n + 1, .nil, h => lgetI (n + 1) .nil h
  | n + 1, _ :: l, h => lgetI n l (Nat.lt_of_succ_lt_succ h)
termination_by n
decreasing_by
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd h (Nat.not_lt_zero _)
  · exact Nat.lt_succ_self _

def lset (x : α) : Nat → List α → List α
  | 0, l => match l with | [] => [] | _ :: l => x :: l
  | n + 1, l => match l with | [] => [] | y :: l => y :: lset x n l

def lpop : List α → List α
  | [] => []
  | x :: l => match l with | [] => [] | y :: l => x :: lpop (y :: l)

def lrep (x : α) : Nat → List α
  | 0 => []
  | n + 1 => x :: lrep x n

/-! ## What they compute -/

theorem lsnoc_eq (l : List α) (x : α) : lsnoc l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [lsnoc, ih]

theorem llen_eq (l : List α) : llen l = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [llen, ih]

theorem ldrop_eq (n : Nat) (l : List α) : ldrop n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [ldrop, ih]

theorem lgetD_eq (d : α) (n : Nat) (l : List α) : (match ldrop n l with | [] => d | x :: _ => x) = l.getD n d := by
  rw [ldrop_eq]
  induction n generalizing l with
  | zero => cases l <;> simp
  | succ n ih => cases l with
    | nil => simp
    | cons x l => simpa using ih l

theorem lgetI_eq (n : Nat) (l : List α) (h : n < llen l) : lgetI n l h = l[n]'(by rw [← llen_eq]; exact h) := by
  induction n generalizing l with
  | zero => cases l with
    | nil => exact absurd h (Nat.not_lt_zero _)
    | cons x l => rw [lgetI]; rfl
  | succ n ih => cases l with
    | nil => exact absurd h (Nat.not_lt_zero _)
    | cons x l => rw [lgetI, ih]; rfl

theorem lset_eq (x : α) (n : Nat) (l : List α) : lset x n l = l.set n x := by
  induction n generalizing l with
  | zero => cases l <;> simp [lset]
  | succ n ih => cases l <;> simp [lset, ih]

theorem lpop_eq (l : List α) : lpop l = l.dropLast := by
  induction l with
  | nil => rfl
  | cons x l ih => cases l with
    | nil => rfl
    | cons y l => simp [lpop, ih]

theorem lrep_eq (x : α) (n : Nat) : lrep x n = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lrep, ih, List.replicate_succ]

/-! ## The array functions -/

@[noinline] def push (a : Array α) (x : α) : Array α := match a with | ⟨l⟩ => ⟨lsnoc l x⟩
@[noinline] def size (a : Array α) : Nat := match a with | ⟨l⟩ => llen l
@[noinline] def getB [i : Inhabited α] (a : Array α) (n : Nat) : α := 
  match i, a with | ⟨d⟩, ⟨l⟩ => match ldrop n l with | [] => d | x :: _ => x
@[noinline] def getI (a : Array α) (n : Nat) (h : n < a.size) : α :=
  match a, h with | ⟨l⟩, h => lgetI n l (by rw [llen_eq]; exact h)
@[noinline] def set (a : Array α) (n : Nat) (x : α) (_h : n < a.size) : Array α := match a with | ⟨l⟩ => ⟨lset x n l⟩
@[noinline] def setB (a : Array α) (n : Nat) (x : α) : Array α := match a with | ⟨l⟩ => ⟨lset x n l⟩
@[noinline] def pop (a : Array α) : Array α := match a with | ⟨l⟩ => ⟨lpop l⟩
@[noinline] def rep (n : Nat) (x : α) : Array α := ⟨lrep x n⟩
@[noinline] def empty (_c : Nat) : Array α := ⟨[]⟩

theorem push_eq : @Array.push = @push := by
  funext α a x; cases a; simp [push, lsnoc_eq]
theorem size_eq : @Array.size = @size := by
  funext α a; cases a; simp [size, llen_eq]
theorem getB_eq : @Array.get!Internal = @getB := by
  funext α i a n
  obtain ⟨d⟩ := i; obtain ⟨l⟩ := a
  refine Eq.trans ?_ (lgetD_eq d n l).symm
  simp [Array.get!Internal, Array.getD, List.getD]; split <;> simp_all [default]
theorem getI_eq : @Array.getInternal = @getI := by
  funext α a n h; cases a; simp [getI, lgetI_eq, Array.getInternal]
theorem set_eq : @Array.set = @set := by
  funext α a n x h; cases a; simp [set, lset_eq]
theorem setB_eq : @Array.set! = @setB := by
  funext α a n x; cases a; simp [setB, lset_eq]
theorem pop_eq : @Array.pop = @pop := by
  funext α a; cases a; simp [pop, lpop_eq]
theorem rep_eq : @Array.replicate = @rep := by
  funext α n x; simp [rep, lrep_eq]
theorem mkEmpty_eq : @Array.mkEmpty = @empty := rfl
theorem emptyWithCapacity_eq : @Array.emptyWithCapacity = @empty := rfl

/-! ## Indices of the type `USize`

Lean's own loops over arrays count with `USize`. In compiled code such an index is a number below `2 ^ 64`. These functions compute with it as pure-veir's
pass `uszDs` does: a number below `2 ^ 62` needs no large number. The theorems are for a machine with 64 bits. -/

/-- `2 ^ 64` is `sq 4294967296`: the front takes literals below `2 ^ 63` only. -/
@[noinline] def sq (n : Nat) : Nat := n * n
def uwrap (n : Nat) : Nat := if n < 4611686018427387904 then n else n % sq 4294967296
@[noinline] def uofNat (n : Nat) : Nat := uwrap n
@[noinline] def uadd (a b : Nat) : Nat := uwrap (a + b)
@[noinline] def umul (a b : Nat) : Nat := uwrap (a * b)
@[noinline] def usub (a b : Nat) : Nat :=
  if a < 4611686018427387904 then if b ≤ a then a - b else uwrap (a + (sq 4294967296 - b)) else uwrap (a + (sq 4294967296 - b))
@[noinline] def usize (a : Array α) : Nat := uwrap (size a)

theorem uwrap_eq (n : Nat) : uwrap n = n % 18446744073709551616 := by
  unfold uwrap sq; split <;> omega

/-! An index of the type `USize` is used by its number. -/

theorem uget_eq (a : Array α) (i : USize) (h : i.toNat < a.size) : a.uget i h = getI a i.toNat h := by
  rw [← getI_eq]; rfl
theorem uset_eq (a : Array α) (i : USize) (x : α) (h : i.toNat < a.size) : a.uset i x h = set a i.toNat x h := by
  rw [← set_eq]; rfl
theorem ultB_eq (a b : USize) : decide (a < b) = decide (a.toNat < b.toNat) := by
  simp [USize.lt_iff_toNat_lt]
theorem uleB_eq (a b : USize) : decide (a ≤ b) = decide (a.toNat ≤ b.toNat) := by
  simp [USize.le_iff_toNat_le]
theorem ueqB_eq (a b : USize) : decide (a = b) = decide (a.toNat = b.toNat) := by
  simp [USize.toNat_inj]

/-- The target has 64 bits. `System.Platform.getNumBits` is opaque in Lean. -/
def numBits (_ : Unit) : { n : Nat // n = 32 ∨ n = 64 } := ⟨64, .inr rfl⟩

variable (h64 : System.Platform.numBits = 64)
include h64

theorem numBits_eq : System.Platform.getNumBits = numBits := by
  funext u; exact Subtype.ext h64

theorem uofNat_eq (n : Nat) : (USize.ofNat n).toNat = uofNat n := by
  simp [uofNat, uwrap_eq, h64]
theorem utoNat_eq (a : USize) : a.toNat = uofNat a.toNat := by
  have := a.toNat_lt_size
  simp only [USize.size, h64] at this
  rw [uofNat, uwrap_eq]; omega
theorem uadd_eq (a b : USize) : (a + b).toNat = uadd a.toNat b.toNat := by
  simp [uadd, uwrap_eq, h64]
theorem umul_eq (a b : USize) : (a * b).toNat = umul a.toNat b.toNat := by
  simp [umul, uwrap_eq, h64]
theorem usub_eq (a b : USize) : (a - b).toNat = usub a.toNat b.toNat := by
  have h1 := a.toNat_lt_size
  have h2 := b.toNat_lt_size
  simp only [USize.size, h64] at h1 h2
  have h3 : (a - b).toNat = (18446744073709551616 - b.toNat + a.toNat) % 18446744073709551616 := by simp [USize.toNat_sub, h64]
  rw [h3]
  unfold usub
  simp only [uwrap_eq, sq, Nat.reduceMul]
  split
  · split <;> omega
  · omega
theorem usize_eq (a : Array α) : a.usize.toNat = usize a := by
  simp [usize, uwrap_eq, h64, Array.usize, ← size_eq]

end Middle.Inline.Arr.Impl
