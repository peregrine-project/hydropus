import Mathlib.Tactic.DeriveCountable
import Mathlib.Logic.Equiv.List
import NaturalModel.SetCodes
import EraseProof.Target

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

/-!
# λ□ terms as sets

The assembly model (`AsmModel.lean`) stores the realizer relation of a code as a set of pairs
`(x, ⌜v⌝)`, so that the codes of a universe form a set. `⌜v⌝ = tset v` is the numeral of an
injective coding `LBTerm → ℕ`; it exists because `LBTerm` is countable (`Countable` derived for
the λ□ syntax and Lean's `Name`). `Lam` is the set of all numerals, an element of every `U_ k`.
-/

namespace NaturalModel.Asm

open ZFSet NaturalModel.SetModel

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

instance : Countable Char :=
  Function.Injective.countable (f := Char.toNat) fun _ _ h => Char.ext (UInt32.toNat_inj.mp h)
instance : Countable String :=
  Function.Injective.countable (f := String.toList) fun _ _ h => String.toList_inj.mp h
instance (n : Nat) : Countable (BitVec n) :=
  Function.Injective.countable (f := BitVec.toNat) fun _ _ h => BitVec.eq_of_toNat_eq h

deriving instance Countable for Lean.Name
deriving instance Countable for Lean.FVarId
deriving instance Countable for ModPath
deriving instance Countable for Kername
deriving instance Countable for BinderName
deriving instance Countable for InductiveId
deriving instance Countable for ProjectionInfo
deriving instance Countable for PrimTag
deriving instance Countable for FixDef
instance : Countable PrimVal := by unfold PrimVal; infer_instance

/-- A chosen injection of a countable type into `ℕ`. -/
noncomputable def ιN (α : Type) [Countable α] : α → Nat :=
  Classical.choose (Countable.exists_injective_nat α)

theorem ιN_inj (α : Type) [Countable α] : Function.Injective (ιN α) :=
  Classical.choose_spec (Countable.exists_injective_nat α)

mutual
/-- An injective coding of λ□ terms by natural numbers (`LBTerm` is a nested inductive type, for
which `Countable` is not derived). -/
noncomputable def tcode : LBTerm → Nat
  | .box => Nat.pair 0 0
  | .bvar n => Nat.pair 1 n
  | .fvar x => Nat.pair 2 (ιN _ x)
  | .lambda b t => Nat.pair 3 (Nat.pair (ιN _ b) (tcode t))
  | .letIn b s t => Nat.pair 4 (Nat.pair (ιN _ b) (Nat.pair (tcode s) (tcode t)))
  | .app s t => Nat.pair 5 (Nat.pair (tcode s) (tcode t))
  | .const k => Nat.pair 6 (ιN _ k)
  | .construct i n l => Nat.pair 7 (Nat.pair (ιN _ i) (Nat.pair n (tcodeL l)))
  | .case p d alts => Nat.pair 8 (Nat.pair (ιN _ p) (Nat.pair (tcode d) (tcodeA alts)))
  | .proj p t => Nat.pair 9 (Nat.pair (ιN _ p) (tcode t))
  | .fix defs i => Nat.pair 10 (Nat.pair (tcodeD defs) i)
  | .prim p => Nat.pair 11 (ιN _ p)
noncomputable def tcodeL : List LBTerm → Nat
  | [] => 0
  | t :: l => Nat.pair (tcode t) (tcodeL l) + 1
noncomputable def tcodeA : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (bs, t) :: l => Nat.pair (Nat.pair (ιN _ bs) (tcode t)) (tcodeA l) + 1
noncomputable def tcodeD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | d :: l => Nat.pair (Nat.pair (ιN _ d.name) (Nat.pair (tcode d.body) d.principalArgIdx))
      (tcodeD l) + 1
end

mutual
theorem tcode_inj : ∀ s t : LBTerm, tcode s = tcode t → s = t
  | .box, t, h => by cases t <;> simp_all [tcode, Nat.pair_eq_pair]
  | .bvar n, t, h => by cases t <;> simp_all [tcode, Nat.pair_eq_pair]
  | .fvar x, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ιN_inj _ h
  | .lambda b s, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨ιN_inj _ h.1, tcode_inj _ _ h.2⟩
  | .letIn b s₁ s₂, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨ιN_inj _ h.1, tcode_inj _ _ h.2.1, tcode_inj _ _ h.2.2⟩
  | .app s₁ s₂, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨tcode_inj _ _ h.1, tcode_inj _ _ h.2⟩
  | .const k, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ιN_inj _ h
  | .construct i n l, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨ιN_inj _ h.1, tcodeL_inj _ _ h.2.2⟩
  | .case p d alts, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨ιN_inj _ h.1, tcode_inj _ _ h.2.1, tcodeA_inj _ _ h.2.2⟩
  | .proj p s, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ⟨ιN_inj _ h.1, tcode_inj _ _ h.2⟩
  | .fix defs i, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact tcodeD_inj _ _ h.1
  | .prim p, t, h => by
    cases t <;> simp_all [tcode, Nat.pair_eq_pair]
    exact ιN_inj _ h
  termination_by structural s _ _ => s
theorem tcodeL_inj : ∀ s t : List LBTerm, tcodeL s = tcodeL t → s = t
  | [], t, h => by cases t <;> simp_all [tcodeL]
  | a :: s, t, h => by
    cases t <;> simp_all [tcodeL, Nat.pair_eq_pair]
    exact ⟨tcode_inj _ _ h.1, tcodeL_inj _ _ h.2⟩
  termination_by structural s _ _ => s
theorem tcodeA_inj : ∀ s t : List (List BinderName × LBTerm), tcodeA s = tcodeA t → s = t
  | [], t, h => by cases t <;> simp_all [tcodeA]
  | (bs, a) :: s, t, h => by
    cases t with
    | nil => simp_all [tcodeA]
    | cons p t =>
      obtain ⟨bs', a'⟩ := p
      simp only [tcodeA, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [ιN_inj _ h.1.1, tcode_inj _ _ h.1.2, tcodeA_inj _ _ h.2]
  termination_by structural s _ _ => s
theorem tcodeD_inj : ∀ s t : List (@FixDef LBTerm), tcodeD s = tcodeD t → s = t
  | [], t, h => by cases t <;> simp_all [tcodeD]
  | d :: s, t, h => by
    cases t with
    | nil => simp_all [tcodeD]
    | cons d' t =>
      obtain ⟨n, b, k⟩ := d
      obtain ⟨n', b', k'⟩ := d'
      simp only [tcodeD, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [ιN_inj _ h.1.1, tcode_inj _ _ h.1.2.1, h.1.2.2, tcodeD_inj _ _ h.2]
  termination_by structural s _ _ => s
end

theorem tcode_injective : Function.Injective tcode := fun s t h => tcode_inj s t h

/-- The set coding a λ□ term. -/
noncomputable def tset (v : LBTerm) : ZFSet.{u} := numeral (tcode v)

theorem tset_injective : Function.Injective tset.{u} :=
  fun _ _ h => tcode_injective (numeral_injective h)

/-- The set of numerals; contains every `tset v`. -/
noncomputable def Lam : ZFSet.{u} := range fun i : Nat => numeral.{u} i

theorem tset_mem_Lam (v : LBTerm) : tset.{u} v ∈ Lam.{u} :=
  mem_range_self (f := fun i : Nat => numeral.{u} i) (tcode v)

theorem Lam_mem_type (k : Nat) : Lam.{u} ∈ U_ k := by
  refine range_mem_type ?_ fun i => numeral_mem_type k i
  refine lt_of_le_of_lt ?_ (Cardinal.inaccessible_isInaccessible.{u} k).aleph0_lt
  have : Countable (Shrink.{u} Nat) := Countable.of_equiv _ (equivShrink _)
  exact Cardinal.mk_le_aleph0

/-- Every element of `Lam` is the code of a term or not; the decoding of a code. -/
theorem mem_Lam {z : ZFSet.{u}} (h : z ∈ Lam.{u}) : ∃ i : Nat, z = numeral i := by
  obtain ⟨i, hi⟩ := mem_range.mp h
  exact ⟨i, hi.symm⟩

end NaturalModel.Asm
