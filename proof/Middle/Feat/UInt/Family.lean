import LcnfProof.PassBN.Semantics
import LcnfProof.PassBN.Kername

/-!
# The fixed-width operations, one proof per operation family

Lean's `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize` are structures over `BitVec w`
(`w = 8, 16, 32, 64` and `System.Platform.numBits`), and their operations are `BitVec`'s at
width `w`. `UFam T` collects what the realised operations need of such a type: its width, `toNat`,
`ofNat`, and the equations of its operations on `toNat` (Lean's lemmas `UInt8.toNat_add`, …,
which Lean's macro `declare_uint_theorems` states for every type). The correctness of each operation family is
proved once, from these fields, for every width `w ≤ 64` (`fam_add`, …): the operation of the
table `AsmNat.uintOpsAt ty w` computes the type's operation on the numbers `toNat x`. The five
instances (`famU8`, …, `famUS`) fill the fields with Lean's lemmas; no proof is made per width.

`realised F` turns the seventeen family theorems into the statement that each operation of the type is
realised: `natOpOf` (the realizer `RNat`'s table) holds, under the operation's name, an operation
of `natOps` with that arity and that meaning. Its hypothesis `TableIn` says that `natOps` contains
the operations of `uintOpsAt F.ty F.w` up to the extension of their meaning: `UInt8`, `UInt16`,
`UInt32` are in `natOps` by `uintOpsAt` itself (`tableIn_at`), `UInt64` and `USize`
by the 64-bit table `uintOpsOf`, which computes the same functions (`tableIn_of`); for
`USize` the width `numBits` must then be 64, the target (`realised_US`).

Reference: none (the realised operations are the route's `Nat` realizer; CertiRocq's
primitive integers `Uint63` are one width, whose operations are given by axioms with their
specifications).
-/

set_option linter.unusedSimpArgs false

open AsmNat Lean LcnfProof.PassB.N

namespace Middle.Feat.UInt

/-! ## The family -/

/-- **A fixed-width unsigned type of `w` bits** as the realised operations see it: the number
`toNat x < 2 ^ w` of a value and Lean's equations of the operations on it. -/
structure UFam (T : Type) [Add T] [Sub T] [Mul T] [Div T] [Mod T] [AndOp T] [OrOp T] [XorOp T]
    [ShiftLeft T] [ShiftRight T] [Complement T] [Neg T] [LT T] [LE T] [DecidableEq T]
    [∀ x y : T, Decidable (x < y)] [∀ x y : T, Decidable (x ≤ y)] where
  /-- The name of the type (the namespace of its operations). -/
  ty : Name
  /-- The width. -/
  w : Nat
  toNat : T → Nat
  ofNat : Nat → T
  toNat_lt : ∀ x, toNat x < 2 ^ w
  toNat_ofNat : ∀ n, toNat (ofNat n) = n % 2 ^ w
  toNat_add : ∀ x y, toNat (x + y) = (toNat x + toNat y) % 2 ^ w
  toNat_sub : ∀ x y, toNat (x - y) = (2 ^ w - toNat y + toNat x) % 2 ^ w
  toNat_mul : ∀ x y, toNat (x * y) = toNat x * toNat y % 2 ^ w
  toNat_div : ∀ x y, toNat (x / y) = toNat x / toNat y
  toNat_mod : ∀ x y, toNat (x % y) = toNat x % toNat y
  toNat_and : ∀ x y, toNat (x &&& y) = toNat x &&& toNat y
  toNat_or : ∀ x y, toNat (x ||| y) = toNat x ||| toNat y
  toNat_xor : ∀ x y, toNat (x ^^^ y) = toNat x ^^^ toNat y
  toNat_shiftLeft : ∀ x y, toNat (x <<< y) = toNat x <<< (toNat y % w) % 2 ^ w
  toNat_shiftRight : ∀ x y, toNat (x >>> y) = toNat x >>> (toNat y % w)
  toNat_not : ∀ x, toNat (~~~x) = 2 ^ w - 1 - toNat x
  toNat_neg : ∀ x, toNat (-x) = (2 ^ w - toNat x) % 2 ^ w
  toNat_inj : ∀ x y, toNat x = toNat y ↔ x = y
  lt_iff : ∀ x y, x < y ↔ toNat x < toNat y
  le_iff : ∀ x y, x ≤ y ↔ toNat x ≤ toNat y

variable {T : Type} [Add T] [Sub T] [Mul T] [Div T] [Mod T] [AndOp T] [OrOp T] [XorOp T]
    [ShiftLeft T] [ShiftRight T] [Complement T] [Neg T] [LT T] [LE T] [DecidableEq T]
    [∀ x y : T, Decidable (x < y)] [∀ x y : T, Decidable (x ≤ y)]

/-! ## The reductions of the table are the identity on represented numbers -/

theorem pow_dvd_w64 {w : Nat} (hw : w ≤ 64) : 2 ^ w ∣ w64 := Nat.pow_dvd_pow 2 hw

/-- A number below `2 ^ w`, `w ≤ 64`, is unchanged by the table's two reductions. -/
theorem red {w : Nat} (hw : w ≤ 64) {a : Nat} (ha : a < 2 ^ w) : a % w64 % 2 ^ w = a := by
  have h1 : a < w64 := Nat.lt_of_lt_of_le ha (Nat.le_of_dvd (by unfold w64; positivity) (pow_dvd_w64 hw))
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ha]

theorem UFam.red (F : UFam T) (hw : F.w ≤ 64) (x : T) : F.toNat x % w64 % 2 ^ F.w = F.toNat x :=
  Middle.Feat.UInt.red hw (F.toNat_lt x)

/-! ## One theorem per operation family, for every width -/

section Fam

variable (F : UFam T) (hw : F.w ≤ 64)
include hw

theorem fam_ofNat (n : Nat) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "ofNat" ∧ op.ar = 1 ∧
      op.f [n] = .nat (F.toNat (F.ofNat n)) := by
  refine ⟨opU1 (.str F.ty "ofNat") (fun a => a % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU1, op1, F.toNat_ofNat, Nat.mod_mod_of_dvd _ (pow_dvd_w64 hw)]

theorem fam_toNat (x : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "toNat" ∧ op.ar = 1 ∧
      op.f [F.toNat x] = .nat (F.toNat x) := by
  refine ⟨opU1 (.str F.ty "toNat") (fun a => a % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU1, op1, F.red hw]

theorem fam_add (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "add" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x + y)) := by
  refine ⟨opU2 (.str F.ty "add") (fun a b => (a % 2 ^ F.w + b % 2 ^ F.w) % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_add]

theorem fam_sub (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "sub" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x - y)) := by
  refine ⟨opU2 (.str F.ty "sub") (fun a b => (2 ^ F.w - b % 2 ^ F.w + a % 2 ^ F.w) % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_sub]

theorem fam_mul (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "mul" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x * y)) := by
  refine ⟨opU2 (.str F.ty "mul") (fun a b => a % 2 ^ F.w * (b % 2 ^ F.w) % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_mul]

theorem fam_div (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "div" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x / y)) := by
  refine ⟨opU2 (.str F.ty "div") (fun a b => a % 2 ^ F.w / (b % 2 ^ F.w)),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_div]

theorem fam_mod (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "mod" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x % y)) := by
  refine ⟨opU2 (.str F.ty "mod") (fun a b => a % 2 ^ F.w % (b % 2 ^ F.w)),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_mod]

theorem fam_land (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "land" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x &&& y)) := by
  refine ⟨opU2 (.str F.ty "land") (fun a b => a % 2 ^ F.w &&& b % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_and]

theorem fam_lor (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "lor" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x ||| y)) := by
  refine ⟨opU2 (.str F.ty "lor") (fun a b => a % 2 ^ F.w ||| b % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_or]

theorem fam_xor (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "xor" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x ^^^ y)) := by
  refine ⟨opU2 (.str F.ty "xor") (fun a b => a % 2 ^ F.w ^^^ b % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_xor]

theorem fam_shiftLeft (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "shiftLeft" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x <<< y)) := by
  refine ⟨opU2 (.str F.ty "shiftLeft") (fun a b => (a % 2 ^ F.w) <<< (b % 2 ^ F.w % F.w) % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_shiftLeft]

theorem fam_shiftRight (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "shiftRight" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x >>> y)) := by
  refine ⟨opU2 (.str F.ty "shiftRight") (fun a b => (a % 2 ^ F.w) >>> (b % 2 ^ F.w % F.w)),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU2, op2, F.red hw, F.toNat_shiftRight]

theorem fam_complement (x : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "complement" ∧ op.ar = 1 ∧
      op.f [F.toNat x] = .nat (F.toNat (~~~x)) := by
  refine ⟨opU1 (.str F.ty "complement") (fun a => 2 ^ F.w - 1 - a % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU1, op1, F.red hw, F.toNat_not]

theorem fam_neg (x : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "neg" ∧ op.ar = 1 ∧
      op.f [F.toNat x] = .nat (F.toNat (-x)) := by
  refine ⟨opU1 (.str F.ty "neg") (fun a => (2 ^ F.w - a % 2 ^ F.w) % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opU1, op1, F.red hw, F.toNat_neg]

theorem fam_decEq (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "decEq" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .dec (decide (x = y)) := by
  refine ⟨opUD (.str F.ty "decEq") (fun a b => a % 2 ^ F.w == b % 2 ^ F.w),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opUD, op2, F.red hw, NatRes.dec.injEq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact F.toNat_inj x y

theorem fam_decLt (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "decLt" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .dec (decide (x < y)) := by
  refine ⟨opUD (.str F.ty "decLt") (fun a b => decide (a % 2 ^ F.w < b % 2 ^ F.w)),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opUD, op2, F.red hw, NatRes.dec.injEq]
  exact decide_eq_decide.mpr (F.lt_iff x y).symm

theorem fam_decLe (x y : T) :
    ∃ op ∈ uintOpsAt F.ty F.w, op.name = .str F.ty "decLe" ∧ op.ar = 2 ∧
      op.f [F.toNat x, F.toNat y] = .dec (decide (x ≤ y)) := by
  refine ⟨opUD (.str F.ty "decLe") (fun a b => decide (a % 2 ^ F.w ≤ b % 2 ^ F.w)),
    by simp only [uintOpsAt, List.mem_cons, true_or, or_true], rfl, rfl, ?_⟩
  simp only [opUD, op2, F.red hw, NatRes.dec.injEq]
  exact decide_eq_decide.mpr (F.le_iff x y).symm

end Fam

/-! ## The five types -/

def famU8 : UFam UInt8 where
  ty := `UInt8
  w := 8
  toNat := UInt8.toNat
  ofNat := UInt8.ofNat
  toNat_lt := UInt8.toNat_lt_size
  toNat_ofNat _ := UInt8.toNat_ofNat'
  toNat_add := UInt8.toNat_add
  toNat_sub := UInt8.toNat_sub
  toNat_mul := UInt8.toNat_mul
  toNat_div := UInt8.toNat_div
  toNat_mod := UInt8.toNat_mod
  toNat_and := UInt8.toNat_and
  toNat_or := UInt8.toNat_or
  toNat_xor := UInt8.toNat_xor
  toNat_shiftLeft := UInt8.toNat_shiftLeft
  toNat_shiftRight := UInt8.toNat_shiftRight
  toNat_not := UInt8.toNat_not
  toNat_neg := UInt8.toNat_neg
  toNat_inj _ _ := UInt8.toNat_inj
  lt_iff _ _ := UInt8.lt_iff_toNat_lt
  le_iff _ _ := UInt8.le_iff_toNat_le

def famU16 : UFam UInt16 where
  ty := `UInt16
  w := 16
  toNat := UInt16.toNat
  ofNat := UInt16.ofNat
  toNat_lt := UInt16.toNat_lt_size
  toNat_ofNat _ := UInt16.toNat_ofNat'
  toNat_add := UInt16.toNat_add
  toNat_sub := UInt16.toNat_sub
  toNat_mul := UInt16.toNat_mul
  toNat_div := UInt16.toNat_div
  toNat_mod := UInt16.toNat_mod
  toNat_and := UInt16.toNat_and
  toNat_or := UInt16.toNat_or
  toNat_xor := UInt16.toNat_xor
  toNat_shiftLeft := UInt16.toNat_shiftLeft
  toNat_shiftRight := UInt16.toNat_shiftRight
  toNat_not := UInt16.toNat_not
  toNat_neg := UInt16.toNat_neg
  toNat_inj _ _ := UInt16.toNat_inj
  lt_iff _ _ := UInt16.lt_iff_toNat_lt
  le_iff _ _ := UInt16.le_iff_toNat_le

def famU32 : UFam UInt32 where
  ty := `UInt32
  w := 32
  toNat := UInt32.toNat
  ofNat := UInt32.ofNat
  toNat_lt := UInt32.toNat_lt_size
  toNat_ofNat _ := UInt32.toNat_ofNat'
  toNat_add := UInt32.toNat_add
  toNat_sub := UInt32.toNat_sub
  toNat_mul := UInt32.toNat_mul
  toNat_div := UInt32.toNat_div
  toNat_mod := UInt32.toNat_mod
  toNat_and := UInt32.toNat_and
  toNat_or := UInt32.toNat_or
  toNat_xor := UInt32.toNat_xor
  toNat_shiftLeft := UInt32.toNat_shiftLeft
  toNat_shiftRight := UInt32.toNat_shiftRight
  toNat_not := UInt32.toNat_not
  toNat_neg := UInt32.toNat_neg
  toNat_inj _ _ := UInt32.toNat_inj
  lt_iff _ _ := UInt32.lt_iff_toNat_lt
  le_iff _ _ := UInt32.le_iff_toNat_le

def famU64 : UFam UInt64 where
  ty := `UInt64
  w := 64
  toNat := UInt64.toNat
  ofNat := UInt64.ofNat
  toNat_lt := UInt64.toNat_lt_size
  toNat_ofNat _ := UInt64.toNat_ofNat'
  toNat_add := UInt64.toNat_add
  toNat_sub := UInt64.toNat_sub
  toNat_mul := UInt64.toNat_mul
  toNat_div := UInt64.toNat_div
  toNat_mod := UInt64.toNat_mod
  toNat_and := UInt64.toNat_and
  toNat_or := UInt64.toNat_or
  toNat_xor := UInt64.toNat_xor
  toNat_shiftLeft := UInt64.toNat_shiftLeft
  toNat_shiftRight := UInt64.toNat_shiftRight
  toNat_not := UInt64.toNat_not
  toNat_neg := UInt64.toNat_neg
  toNat_inj _ _ := UInt64.toNat_inj
  lt_iff _ _ := UInt64.lt_iff_toNat_lt
  le_iff _ _ := UInt64.le_iff_toNat_le

/-- `USize` at its width `System.Platform.numBits` (32 or 64). -/
def famUS : UFam USize where
  ty := `USize
  w := System.Platform.numBits
  toNat := USize.toNat
  ofNat := USize.ofNat
  toNat_lt := USize.toNat_lt_size
  toNat_ofNat _ := USize.toNat_ofNat'
  toNat_add := USize.toNat_add
  toNat_sub := USize.toNat_sub
  toNat_mul := USize.toNat_mul
  toNat_div := USize.toNat_div
  toNat_mod := USize.toNat_mod
  toNat_and := USize.toNat_and
  toNat_or := USize.toNat_or
  toNat_xor := USize.toNat_xor
  toNat_shiftLeft := USize.toNat_shiftLeft
  toNat_shiftRight := USize.toNat_shiftRight
  toNat_not := USize.toNat_not
  toNat_neg := USize.toNat_neg
  toNat_inj _ _ := USize.toNat_inj
  lt_iff _ _ := USize.lt_iff_toNat_lt
  le_iff _ _ := USize.le_iff_toNat_le

theorem famUS_w_le : famUS.w ≤ 64 := by
  show System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> omega

/-! ## The operations of a type are realised -/

/-- **The table of a type in `natOps`**: for each operation of `uintOpsAt ty w`, `natOps` has an
operation of the same name, arity and function. -/
def TableIn (ty : Name) (w : Nat) : Prop :=
  ∀ op ∈ uintOpsAt ty w, ∃ op' ∈ natOps, op'.name = op.name ∧ op'.ar = op.ar ∧ op'.f = op.f

/-- The kernel names of the operations of `natOps` are distinct. -/
theorem natOps_kn_nodup : (natOps.map fun op => toKername op.name).Nodup := by decide

/-- The realizer's table finds an operation of `natOps` by its kernel name. -/
theorem natOpOf_of_mem {op : NatOp} (h : op ∈ natOps) : natOpOf (toKername op.name) = some op := by
  unfold natOpOf
  suffices ∀ {l : List NatOp}, (l.map fun o => toKername o.name).Nodup → op ∈ l →
      l.find? (fun o => toKername o.name == toKername op.name) = some op from
    this natOps_kn_nodup h
  intro l
  induction l with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons a l ih =>
    intro hl h
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (toKername a.name == toKername op.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hl.1 (e ▸ List.mem_map_of_mem (f := fun o => toKername o.name) h)
      rw [List.find?_cons, hne]
      exact ih hl.2 h

/-- From a family theorem to the realizer's table. -/
theorem realised_of {ty : Name} {w : Nat} (hT : TableIn ty w) {s : String} {ar : Nat}
    {xs : List Nat} {r : NatRes}
    (h : ∃ op ∈ uintOpsAt ty w, op.name = .str ty s ∧ op.ar = ar ∧ op.f xs = r) :
    ∃ op, natOpOf (toKername (.str ty s)) = some op ∧ op.ar = ar ∧ op.f xs = r := by
  obtain ⟨op, hop, hn, ha, hf⟩ := h
  obtain ⟨op', hop', hn', ha', hf'⟩ := hT op hop
  refine ⟨op', ?_, ha'.trans ha, by rw [hf', hf]⟩
  rw [← hn, ← hn']
  exact natOpOf_of_mem hop'

/-- **The realised operations of a fixed-width type**: each of its seventeen operations is, under
its name, an operation of the realizer's table (`natOpOf`, the table of `RNat`) with its arity,
which computes Lean's definition on the numbers `toNat` of the arguments, for all arguments. -/
structure Realised (F : UFam T) : Prop where
  ofNat : ∀ n, ∃ op, natOpOf (toKername (.str F.ty "ofNat")) = some op ∧ op.ar = 1 ∧
    op.f [n] = .nat (F.toNat (F.ofNat n))
  toNat : ∀ x, ∃ op, natOpOf (toKername (.str F.ty "toNat")) = some op ∧ op.ar = 1 ∧
    op.f [F.toNat x] = .nat (F.toNat x)
  add : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "add")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x + y))
  sub : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "sub")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x - y))
  mul : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "mul")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x * y))
  div : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "div")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x / y))
  mod : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "mod")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x % y))
  land : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "land")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x &&& y))
  lor : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "lor")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x ||| y))
  xor : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "xor")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x ^^^ y))
  shiftLeft : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "shiftLeft")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x <<< y))
  shiftRight : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "shiftRight")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .nat (F.toNat (x >>> y))
  complement : ∀ x, ∃ op, natOpOf (toKername (.str F.ty "complement")) = some op ∧ op.ar = 1 ∧
    op.f [F.toNat x] = .nat (F.toNat (~~~x))
  neg : ∀ x, ∃ op, natOpOf (toKername (.str F.ty "neg")) = some op ∧ op.ar = 1 ∧
    op.f [F.toNat x] = .nat (F.toNat (-x))
  decEq : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "decEq")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .dec (decide (x = y))
  decLt : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "decLt")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .dec (decide (x < y))
  decLe : ∀ x y, ∃ op, natOpOf (toKername (.str F.ty "decLe")) = some op ∧ op.ar = 2 ∧
    op.f [F.toNat x, F.toNat y] = .dec (decide (x ≤ y))

/-- **The family's operations are realised**, for every width `w ≤ 64` whose table is in
`natOps`. -/
theorem realised (F : UFam T) (hw : F.w ≤ 64) (hT : TableIn F.ty F.w) : Realised F :=
  ⟨fun n => realised_of hT (fam_ofNat F hw n), fun x => realised_of hT (fam_toNat F hw x),
   fun x y => realised_of hT (fam_add F hw x y), fun x y => realised_of hT (fam_sub F hw x y),
   fun x y => realised_of hT (fam_mul F hw x y), fun x y => realised_of hT (fam_div F hw x y),
   fun x y => realised_of hT (fam_mod F hw x y), fun x y => realised_of hT (fam_land F hw x y),
   fun x y => realised_of hT (fam_lor F hw x y), fun x y => realised_of hT (fam_xor F hw x y),
   fun x y => realised_of hT (fam_shiftLeft F hw x y),
   fun x y => realised_of hT (fam_shiftRight F hw x y),
   fun x => realised_of hT (fam_complement F hw x), fun x => realised_of hT (fam_neg F hw x),
   fun x y => realised_of hT (fam_decEq F hw x y), fun x y => realised_of hT (fam_decLt F hw x y),
   fun x y => realised_of hT (fam_decLe F hw x y)⟩

/-! ## The tables of the five types -/

/-- The fixed-width operations are operations of `natOps`. -/
theorem uintOps_natOps {op : NatOp} (h : op ∈ uintOps) : op ∈ natOps :=
  List.mem_append_left _ (List.mem_append_right _ h)

/-- A table of `uintOpsS` is in `natOps` as it stands. -/
theorem tableIn_at {ty : Name} {w : Nat} (h : ∀ op ∈ uintOpsAt ty w, op ∈ natOps) :
    TableIn ty w := fun op hop => ⟨op, h op hop, rfl, rfl, rfl⟩

theorem tableIn_u8 : TableIn `UInt8 8 :=
  tableIn_at fun _ h => uintOps_natOps (List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_left _ h)))

theorem tableIn_u16 : TableIn `UInt16 16 :=
  tableIn_at fun _ h => uintOps_natOps (List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ h)))

theorem tableIn_u32 : TableIn `UInt32 32 :=
  tableIn_at fun _ h => uintOps_natOps (List.mem_append_right _
    (List.mem_append_right _ h))

/-- The operations of a list related position by position to those of another are related to one
of them. -/
theorem Forall₂.exists_of_mem {R : NatOp → NatOp → Prop} :
    ∀ {l₁ l₂ : List NatOp}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hl, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := Forall₂.exists_of_mem hl h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- 64-bit table `uintOpsOf ty` computes, position by position, the functions of
`uintOpsAt ty 64`. -/
theorem at64_agree (ty : Name) :
    List.Forall₂ (fun a b : NatOp => b.name = a.name ∧ b.ar = a.ar ∧ b.f = a.f)
      (uintOpsAt ty 64) (uintOpsOf ty) := by
  have hr : ∀ a : Nat, a % w64 % 2 ^ 64 = a % w64 := fun a => Nat.mod_mod a (2 ^ 64)
  simp only [uintOpsAt, uintOpsOf]
  repeat' refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ ?_
  all_goals first
    | exact List.Forall₂.nil
    | (funext xs; simp only [opU1, opU2, opUD, op1, op2]; split <;> (try simp only [hr]) <;> rfl)

/-- 64-bit table, in `natOps`, gives the table of `uintOpsAt ty 64`. -/
theorem tableIn_of {ty : Name} (h : ∀ op ∈ uintOpsOf ty, op ∈ natOps) : TableIn ty 64 := by
  intro op hop
  obtain ⟨op', hop', hr⟩ := Forall₂.exists_of_mem (at64_agree ty) hop
  exact ⟨op', h op' hop', hr⟩

theorem tableIn_u64 : TableIn `UInt64 64 :=
  tableIn_of fun _ h => uintOps_natOps (List.mem_append_left _ (List.mem_append_left _ h))

theorem tableIn_us : TableIn `USize 64 :=
  tableIn_of fun _ h => uintOps_natOps (List.mem_append_left _ (List.mem_append_right _ h))

/-- **The operations of `UInt8` are realised.** -/
theorem realised_U8 : Realised famU8 := realised famU8 (by decide) tableIn_u8

/-- **The operations of `UInt16` are realised.** -/
theorem realised_U16 : Realised famU16 := realised famU16 (by decide) tableIn_u16

/-- **The operations of `UInt32` are realised.** -/
theorem realised_U32 : Realised famU32 := realised famU32 (by decide) tableIn_u32

/-- **The operations of `UInt64` are realised** (the table). -/
theorem realised_U64 : Realised famU64 := realised famU64 (by decide) tableIn_u64

/-- **The operations of `USize` are realised** on the target, `System.Platform.numBits = 64`
(the table is the 64-bit one). -/
theorem realised_US (hb : System.Platform.numBits = 64) : Realised famUS :=
  realised famUS famUS_w_le (by show TableIn `USize System.Platform.numBits; rw [hb]; exact tableIn_us)

end Middle.Feat.UInt
