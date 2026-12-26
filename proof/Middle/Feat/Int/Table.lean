import Middle.Feat.Array.LcnfT
import Middle.Feat.Int.Realised

/-!
# `Int`'s operations as a table of operations

the tables of operations (`OpTable`, `TableOk`, `LcnfT.lean`) are the form in
which the operations of a builtin type enter the generic statements of the route
(`checked_correct_T`; `uintTbl` for the fixed-width types). `intTbl` holds the sixteen
`@[extern]` operations of `Int` in Lean v4.36.0, as functions on
first-order values whose integers are the constructor spines `intV` of the kernel front:

* The nine entries of the realiser table `aiOps` (`ofNat`, `negSucc`, `add`, `sub`,
  `mul`, `neg`, `ediv`, `emod`, `decEq`);
* `Int.tdiv`, `Int.tmod` (T-rounding), `Int.decLt`, `Int.decLe`, `Int.decNonneg`, `Int.natAbs`
  and `Int.divExact` (two integers and the erased proof of divisibility, `opInt2B`), which are
  appended to `aiOps`.

`intTbl_agree`: the sixteen entries of `intTbl` are `aiTable`'s, so the kernel front's realizer
computes them.

`tableOk_intTbl`: `intTbl` satisfies `TableOk`. `intRealisedT`, `IntRealisedX`: every entry, on
every argument list, returns a value exactly on the values of integers (a number for the
constructors; two integers and `□` for `divExact`), and that value is Lean's result.

`Int.toNat` is not `@[extern]`: it is compiled from its body (a `match` on `Int`) and is not an
entry.
-/

open Lean EraseProof

namespace Middle.Feat.Int

open Middle.MachineFrag Middle.LBoxNat Middle.Feat.Array

/-- **The `@[extern]` operations of `Int`**: Lean name, arity, function on first-order values. -/
def intTbl : OpTable :=
  (``Int.ofNat, 1, opNatInt Int.ofNat) ::
    (``Int.negSucc, 1, opNatInt Int.negSucc) ::
    (``Int.add, 2, opInt2 fun x y => intV (x + y)) ::
    (``Int.sub, 2, opInt2 fun x y => intV (x - y)) ::
    (``Int.mul, 2, opInt2 fun x y => intV (x * y)) ::
    (``Int.neg, 1, opInt1 fun x => intV (-x)) ::
    (``Int.ediv, 2, opInt2 fun x y => intV (x / y)) ::
    (``Int.emod, 2, opInt2 fun x y => intV (x % y)) ::
    (``Int.decEq, 2, opInt2 fun x y => decV (decide (x = y))) ::
    (``Int.tdiv, 2, opInt2 fun x y => intV (Int.tdiv x y)) ::
    (``Int.tmod, 2, opInt2 fun x y => intV (Int.tmod x y)) ::
    (``Int.divExact, 3, opInt2B fun x y => intV (x / y)) ::
    (``Int.decLt, 2, opInt2 fun x y => decV (decide (x < y))) ::
    (``Int.decLe, 2, opInt2 fun x y => decV (decide (x ≤ y))) ::
    (``Int.decNonneg, 1, opInt1 fun x => decV (decide (0 ≤ x))) ::
    (``Int.natAbs, 1, opInt1 fun x => FV.nat x.natAbs) :: List.nil

/-- **`intTbl` satisfies `TableOk`.** -/
theorem tableOk_intTbl : TableOk intTbl where
  ar_pos := by
    intro e he
    simp only [intTbl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  table := by
    intro e he
    simp only [intTbl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  nat := by
    intro c hc
    simp only [LcnfProof.builtinNames, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  succ := rfl

/-- **The kernel front's realiser table computes the sixteen entries of `intTbl`.** -/
theorem intTbl_agree : ∀ c ∈ (``Int.ofNat :: ``Int.negSucc :: ``Int.add :: ``Int.sub ::
    ``Int.mul :: ``Int.neg :: ``Int.ediv :: ``Int.emod :: ``Int.decEq :: ``Int.tdiv :: ``Int.tmod ::
    ``Int.decLt :: ``Int.decLe :: ``Int.decNonneg :: ``Int.natAbs :: ``Int.divExact :: List.nil),
    tblOf intTbl (toKername c) = aiTable (toKername c) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

theorem spec2B_of {t : FOTable} {c : Name} {f : Int → Int → FV}
    (h : t (toKername c) = some (3, opInt2B f)) :
    ∃ g, t (toKername c) = some (3, g) ∧
      ∀ vs r, g vs = some r ↔ ∃ x y, vs = intV x :: intV y :: FV.box :: List.nil ∧ r = f x y := by
  refine ⟨_, h, fun vs r => ?_⟩
  constructor
  · intro hg
    match vs, hg with
    | a :: b :: .box :: List.nil, hg =>
      simp only [opInt2B] at hg
      split at hg
      · rename_i x y hx hy
        cases hg
        exact ⟨x, y, by rw [asInt_intV hx, asInt_intV hy], rfl⟩
      · cases hg
  · rintro ⟨x, y, rfl, rfl⟩
    simp [opInt2B, asInt_intV_self]

/-- The entries of `intTbl` beyond `IntRealised`, with Lean's meaning on every argument. -/
structure IntRealisedX (t : FOTable) : Prop where
  tdiv : Spec2 t ``Int.tdiv fun x y => intV (Int.tdiv x y)
  tmod : Spec2 t ``Int.tmod fun x y => intV (Int.tmod x y)
  divExact : ∃ g, t (toKername ``Int.divExact) = some (3, g) ∧
    ∀ vs r, g vs = some r ↔
      ∃ x y, vs = intV x :: intV y :: FV.box :: List.nil ∧ r = intV (Int.ediv x y)
  decLt : Spec2 t ``Int.decLt fun x y => decV (decide (x < y))
  decLe : Spec2 t ``Int.decLe fun x y => decV (decide (x ≤ y))
  decNonneg : Spec1 t ``Int.decNonneg fun x => decV (decide (0 ≤ x))
  natAbs : Spec1 t ``Int.natAbs fun x => FV.nat (Int.natAbs x)

/-- **Every entry of `intTbl`, on every argument.** -/
theorem intRealisedT : IntRealised (tblOf intTbl) ∧ IntRealisedX (tblOf intTbl) :=
  ⟨{ ofNat := specN_of rfl, negSucc := specN_of rfl, add := spec2_of rfl, sub := spec2_of rfl,
     mul := spec2_of rfl, neg := spec1_of rfl, ediv := spec2_of rfl, emod := spec2_of rfl,
     decEq := spec2_of rfl },
   { tdiv := spec2_of rfl, tmod := spec2_of rfl, divExact := spec2B_of rfl,
     decLt := spec2_of rfl, decLe := spec2_of rfl, decNonneg := spec1_of rfl,
     natAbs := spec1_of rfl }⟩

/-- The meaning of the `divExact` entry: Lean's `Int.divExact` is `Int.ediv`. -/
theorem divExact_eq (x y : Int) (h : y ∣ x) : Int.divExact x y h = Int.ediv x y := rfl

/-- The meaning of the `decNonneg` entry: `Int.NonNeg x` is `0 ≤ x`. -/
theorem nonNeg_iff (x : Int) : Int.NonNeg x ↔ 0 ≤ x := by
  grind only [Int.nonneg_def, Int.nonneg_or_nonneg_neg]

/-! ## Unions of tables -/

/-- **The union of two tables with disjoint kernel names satisfies `TableOk`** (for instance
`intTbl` with `uintTbl`, or with `listOps`). -/
theorem tableOk_append {T U : OpTable} (hT : TableOk T) (hU : TableOk U)
    (hd : ∀ e ∈ U, tblOf T (toKername e.1) = none) : TableOk (T ++ U) where
  ar_pos := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hT.ar_pos e h
    · exact hU.ar_pos e h
  table := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · have h1 := hT.table e h
      simp only [tblOf, List.find?_append] at h1 ⊢
      cases hf : T.find? (fun e' => toKername e'.1 == toKername e.1) with
      | none => simp [hf] at h1
      | some e' => simpa [hf] using h1
    · have h1 := hU.table e h
      have h2 := hd e h
      simp only [tblOf, List.find?_append] at h1 h2 ⊢
      cases hf : T.find? (fun e' => toKername e'.1 == toKername e.1) with
      | none => simpa [hf] using h1
      | some e' => simp [hf] at h2
  nat := by
    intro c hc
    obtain ⟨h1, h2⟩ := hT.nat c hc
    obtain ⟨h3, h4⟩ := hU.nat c hc
    refine ⟨by simp [List.find?_append, h1, h3], ?_⟩
    simp only [tblOf, Option.map_eq_none_iff] at h2 h4 ⊢
    simp [List.find?_append, h2, h4]
  succ := by
    have h1 := hT.succ
    have h2 := hU.succ
    simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1 h2 ⊢
    simp [List.find?_append, h1, h2]

/-- An instance: the list table with the `Int` table. -/
theorem tableOk_listInt : TableOk (listOps ++ intTbl) :=
  tableOk_append tableOk_listOps tableOk_intTbl fun e he => by
    simp only [intTbl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl

end Middle.Feat.Int
