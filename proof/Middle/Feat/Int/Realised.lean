import Middle.MachineFrag.OpsInt

/-!
# The `Int` operations of the realiser table, on every argument

The kernel front realises `Int`'s `@[extern]` operations by the first-order
table `aiOps` (`ArrayInt.lean`), whose values are constructor spines: the value relation of an
integer `x` is `intV x` (`Int.ofNat (enc n)`, `Int.negSucc (enc n)`), and `asInt` is its inverse
(`asInt_intV_iff`). The table `AsmNat.natOps` takes numbers only, so an operation with an
`Int` argument is not one of its entries (deviation D1 of the `Int` table, as `ofBitVec`);
`IntRealised` is the statement of `Realised` for the `Int` entries of `aiTable`:

* each entry is the table's entry for its kernel name, with its arity;
* on every argument list, the entry's function returns a value exactly when the arguments are the
  values of integers (or of a number, for the constructors), and the value is Lean's result
  (`intV (x + y)`, `decV (decide (x = y))`, ...).

`intRealised` proves it for the nine entries of the table: `Int.ofNat`, `Int.negSucc`, `Int.add`,
`Int.sub`, `Int.mul`, `Int.neg`, `Int.ediv`, `Int.emod`, `Int.decEq`.
-/

open Lean EraseProof

namespace Middle.Feat.Int

open Middle.MachineFrag Middle.LBoxNat

/-! ## The value relation -/

theorem asInt_intV_self (x : Int) : asInt (intV x) = some x := by
  cases x <;> simp [asInt, intV, indEq]

/-- **`asInt` is the inverse of the value relation `intV`.** -/
theorem asInt_intV_iff {a : FV} {x : Int} : asInt a = some x ↔ a = intV x :=
  ⟨asInt_intV, fun h => h ▸ asInt_intV_self x⟩

theorem intV_injective : Function.Injective intV := fun x y h => by
  have := asInt_intV_self x
  rw [h, asInt_intV_self] at this
  exact (Option.some.inj this).symm

/-! ## The specification of an entry -/

/-- A unary operation on integers in the first-order table `t`: the entry of `c` has arity `1`, and
its function returns a value exactly on the value of an integer `x`, namely `f x`. -/
def Spec1 (t : FOTable) (c : Name) (f : Int → FV) : Prop :=
  ∃ g, t (toKername c) = some (1, g) ∧
    ∀ vs r, g vs = some r ↔ ∃ x, vs = intV x :: List.nil ∧ r = f x

/-- A binary operation on integers. -/
def Spec2 (t : FOTable) (c : Name) (f : Int → Int → FV) : Prop :=
  ∃ g, t (toKername c) = some (2, g) ∧
    ∀ vs r, g vs = some r ↔ ∃ x y, vs = intV x :: intV y :: List.nil ∧ r = f x y

/-- A constructor of `Int` from a number. -/
def SpecN (t : FOTable) (c : Name) (f : Nat → Int) : Prop :=
  ∃ g, t (toKername c) = some (1, g) ∧
    ∀ vs r, g vs = some r ↔ ∃ n, vs = FV.nat n :: List.nil ∧ r = intV (f n)

theorem spec1_of {t : FOTable} {c : Name} {f : Int → FV}
    (h : t (toKername c) = some (1, opInt1 f)) :
    Spec1 t c f := by
  refine ⟨_, h, fun vs r => ?_⟩
  constructor
  · intro hg
    rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [opInt1, reduceCtorEq] at hg
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    exact ⟨x, by rw [asInt_intV hx], rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    simp [opInt1, asInt_intV_self]

theorem spec2_of {t : FOTable} {c : Name} {f : Int → Int → FV}
    (h : t (toKername c) = some (2, opInt2 f)) : Spec2 t c f := by
  refine ⟨_, h, fun vs r => ?_⟩
  constructor
  · intro hg
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp only [opInt2, reduceCtorEq] at hg
    split at hg
    · rename_i x y hx hy
      cases hg
      exact ⟨x, y, by rw [asInt_intV hx, asInt_intV hy], rfl⟩
    · cases hg
  · rintro ⟨x, y, rfl, rfl⟩
    simp [opInt2, asInt_intV_self]

theorem specN_of {t : FOTable} {c : Name} {f : Nat → Int}
    (h : t (toKername c) = some (1, opNatInt f)) : SpecN t c f := by
  refine ⟨_, h, fun vs r => ?_⟩
  constructor
  · intro hg
    rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [opNatInt, reduceCtorEq] at hg
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨n, hn, rfl⟩ := hg
    cases a <;> simp [asNat] at hn
    subst hn
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    simp [opNatInt, asNat]

/-! ## The `Int` entries of the table -/

/-- **The `Int` operations of a first-order table `t` with Lean's meaning, on every argument.** -/
structure IntRealised (t : FOTable) : Prop where
  ofNat : SpecN t ``Int.ofNat Int.ofNat
  negSucc : SpecN t ``Int.negSucc Int.negSucc
  add : Spec2 t ``Int.add fun x y => intV (Int.add x y)
  sub : Spec2 t ``Int.sub fun x y => intV (Int.sub x y)
  mul : Spec2 t ``Int.mul fun x y => intV (Int.mul x y)
  neg : Spec1 t ``Int.neg fun x => intV (Int.neg x)
  ediv : Spec2 t ``Int.ediv fun x y => intV (Int.ediv x y)
  emod : Spec2 t ``Int.emod fun x y => intV (Int.emod x y)
  decEq : Spec2 t ``Int.decEq fun x y => decV (decide (x = y))

/-- The realiser table of the kernel front. -/
theorem intRealised : IntRealised aiTable where
  ofNat := specN_of rfl
  negSucc := specN_of rfl
  add := spec2_of rfl
  sub := spec2_of rfl
  mul := spec2_of rfl
  neg := spec1_of rfl
  ediv := spec2_of rfl
  emod := spec2_of rfl
  decEq := spec2_of rfl

end Middle.Feat.Int
