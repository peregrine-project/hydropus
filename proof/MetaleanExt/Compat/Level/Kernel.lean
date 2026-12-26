/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Raw.Normalize
public import Metalean.Level.Raw.Decide
public import Metalean.Level.Quot.Order
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Structure

/-!
# Compatibility: decisions of level equality and order that the kernel evaluates

Upstream decides the equivalence of raw levels (`RawLevel.decEquiv`) through `RawLevel.normalize`,
whose helpers `normLt`/`normLtBase`, `mergeOffsets` and `normalizeAux`/`normArgs`, and core's
`List.mergeSort` and `List.merge`, are defined by well-founded recursion. The kernel does not
unfold `WellFounded.fix`, so a proof by kernel evaluation (`decide +kernel`, `Eq.refl` checked by
the kernel) of a check that compares two levels does not reduce, even for `zero = zero`.

This module gives a fuel twin of each of these functions: `fooF k` is defined by structural
recursion on the fuel `k`, its case at fuel `0` is `foo` itself, and `fooF_eq : fooF k … = foo …`
holds for every fuel. The kernel evaluates `fooF k` without unfolding `foo` as long as the fuel
does not run out. On top of them:

* `RawLevel.simpImax`, which rewrites `imax a b` to `max a b` where `b` is syntactically positive
  (`neverZero`), and preserves the value (`eval_simpImax`);
* `RawLevel.decEquivK`, a decision of `≈` (`decEquivK_iff`): the normal forms after `simpImax`
  compared syntactically, then the normal forms themselves, then upstream's `decEquiv` (reached by
  the kernel only when two equivalent levels have different normal forms in both comparisons; its
  `normalForm` is defined by well-founded recursion, and the kernel's evaluation of it does not
  finish: `imax (max 1 u) (max 1 u)` against `max 1 u` passes 8 GB within 2 minutes);
* `RawLevel.decLeK`, a decision of `≤` through `l₁ ≤ l₂ ↔ max l₁ l₂ ≈ l₂` (`decLeK_iff`);
* instances of priority `high` for `DecidableEq (Level ℓ)`, `DecidableLE (Level ℓ)`,
  `Inductive.LevelOK`, `Inductive.Subsingleton`, `Inductive.LargeElim`,
  `Inductive.RecAllowed` and `Inductive.IsStructure` built from them (upstream's
  `IsStructure.instDecidable` decides `LargeElim` through upstream's level instances: the kernel
  does not reduce `(param 0 : Level 2) ≤ max (max 1 (param 0)) (param 1)`, the comparison of a
  field of `PProd` with its level, through them). A `Decidable` instance is unique up to equality
  (`Subsingleton (Decidable p)`), so a definition elaborated with these instances decides the same
  propositions as with upstream's.

Counterpart: none (an implementation device for kernel evaluation; the level normaliser is
upstream's).
-/

@[expose] public section

namespace Metalean.Kernel

/-! ## `List.merge` and `List.mergeSort` -/

section List

variable {α : Type _} (le : α → α → Bool)

/-- `List.merge` with fuel; at fuel `0` it is `List.merge`. -/
def mergeF : Nat → List α → List α → List α
  | 0, xs, ys => List.merge xs ys le
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | k + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeF k xs (y :: ys) else y :: mergeF k (x :: xs) ys

theorem mergeF_eq : ∀ (k : Nat) (xs ys : List α), mergeF le k xs ys = List.merge xs ys le
  | 0, _, _ => rfl
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | k + 1, x :: xs, y :: ys => by
    rw [mergeF, List.cons_merge_cons, mergeF_eq k, mergeF_eq k]

/-- `List.mergeSort` with fuel; at fuel `0` it is `List.mergeSort`. A list of length at least two
is split into its first `⌈n/2⌉` elements and the rest (`List.mergeSort_append`: any balanced
split gives the same result); the merge gets the length of the list as its fuel. -/
def mergeSortF : Nat → List α → List α
  | 0, xs => xs.mergeSort le
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | k + 1, a :: b :: xs =>
    mergeF le (xs.length + 2) (mergeSortF k ((a :: b :: xs).take ((xs.length + 3) / 2)))
      (mergeSortF k ((a :: b :: xs).drop ((xs.length + 3) / 2)))

theorem mergeSortF_eq : ∀ (k : Nat) (xs : List α), mergeSortF le k xs = xs.mergeSort le
  | 0, _ => rfl
  | _ + 1, [] => by simp [mergeSortF]
  | _ + 1, [a] => by simp [mergeSortF]
  | k + 1, a :: b :: xs => by
    rw [mergeSortF, mergeF_eq, mergeSortF_eq k, mergeSortF_eq k,
      ← List.mergeSort_append _ _ (by simp; omega) (by simp; omega), List.take_append_drop]

end List

/-! ## The normaliser of raw levels -/

section Normalize

variable {ℓ : Nat}

open RawLevel

/-- The body of `RawLevel.normLtBase` over a comparison `r` of the arguments. -/
def normLtBaseWith (r : RawLevel ℓ → RawLevel ℓ → Bool) : RawLevel ℓ → RawLevel ℓ → Bool
  | .param p₁, .param p₂ => p₁ < p₂
  | .max a₁ b₁, .max a₂ b₂ | .imax a₁ b₁, .imax a₂ b₂ => if a₁ = a₂ then r b₁ b₂ else r a₁ a₂
  | l₁, l₂ => kindIdx l₁ < kindIdx l₂

theorem normLtBase_eq (a b : RawLevel ℓ) : normLtBase a b = normLtBaseWith normLt a b := by
  cases a <;> cases b <;> simp [normLtBase, normLtBaseWith]

/-- `RawLevel.normLt` with fuel; at fuel `0` it is `RawLevel.normLt`. -/
def normLtF : Nat → RawLevel ℓ → RawLevel ℓ → Bool
  | 0, a, b => normLt a b
  | k + 1, a, b =>
    if (toOffset a).1 = (toOffset b).1 then (toOffset a).2 < (toOffset b).2
    else normLtBaseWith (normLtF k) (toOffset a).1 (toOffset b).1

theorem normLtF_eq : ∀ (k : Nat) (a b : RawLevel ℓ), normLtF k a b = normLt a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    have ih : normLtF k = (normLt : RawLevel ℓ → RawLevel ℓ → Bool) :=
      funext fun a => funext fun b => normLtF_eq k a b
    rw [normLtF, ih, normLt, normLtBase_eq]

/-- `RawLevel.mergeOffsets` with fuel; at fuel `0` it is `RawLevel.mergeOffsets`. -/
def mergeOffsetsF : Nat → List (RawLevel ℓ) → List (RawLevel ℓ)
  | 0, l => mergeOffsets l
  | k + 1, a :: b :: rest =>
    if (toOffset a).1 = (toOffset b).1 then
      if (toOffset a).2 < (toOffset b).2 then mergeOffsetsF k (b :: rest)
      else mergeOffsetsF k (a :: rest)
    else a :: mergeOffsetsF k (b :: rest)
  | _ + 1, l => l

theorem mergeOffsetsF_eq : ∀ (k : Nat) (l : List (RawLevel ℓ)), mergeOffsetsF k l = mergeOffsets l
  | 0, _ => rfl
  | _ + 1, [] => by simp [mergeOffsetsF, mergeOffsets]
  | _ + 1, [a] => by simp [mergeOffsetsF, mergeOffsets]
  | k + 1, a :: b :: rest => by
    rw [mergeOffsetsF, mergeOffsets, mergeOffsetsF_eq k, mergeOffsetsF_eq k]

/-- The body of `RawLevel.normArgs` over a normaliser `rA`: structural in the level. -/
def normArgsWith (rA : Nat → RawLevel ℓ → RawLevel ℓ) : RawLevel ℓ → List (RawLevel ℓ)
  | .max l₁ l₂ => normArgsWith rA l₁ ++ normArgsWith rA l₂
  | l => maxArgs (rA 0 l)

theorem normArgs_eq (l : RawLevel ℓ) : normArgs l = normArgsWith normalizeAux l := by
  induction l with
  | max l₁ l₂ ih₁ ih₂ => rw [normArgs, normArgsWith, ih₁, ih₂]
  | zero | succ | imax | param => simp [normArgs, normArgsWith]

/-- `RawLevel.normalizeAux` with fuel; at fuel `0` it is `RawLevel.normalizeAux`. The sort, the
merge of offsets and the comparison inside get the remaining fuel. -/
def normalizeAuxF : Nat → Nat → RawLevel ℓ → RawLevel ℓ
  | 0, k, l => normalizeAux k l
  | f + 1, k, .succ l => normalizeAuxF f (k + 1) l
  | f + 1, k, .imax l₁ l₂ => succN (mkIMax (normalizeAuxF f 0 l₁) (normalizeAuxF f 0 l₂)) k
  | f + 1, k, .max l₁ l₂ =>
    mkMaxList ((mergeOffsetsF f (dropExplicit
      (mergeSortF (fun a b => !normLtF f b a) f
        (normArgsWith (normalizeAuxF f) l₁ ++ normArgsWith (normalizeAuxF f) l₂)))).map
      (succN · k))
  | _ + 1, k, l => succN l k

theorem normalizeAuxF_eq : ∀ (f k : Nat) (l : RawLevel ℓ), normalizeAuxF f k l = normalizeAux k l
  | 0, _, _ => rfl
  | f + 1, k, l => by
    have ih : normalizeAuxF f = (normalizeAux : Nat → RawLevel ℓ → RawLevel ℓ) :=
      funext fun k => funext fun l => normalizeAuxF_eq f k l
    have hlt : (fun a b : RawLevel ℓ => !normLtF f b a) = fun a b => !normLt b a :=
      funext fun a => funext fun b => by rw [normLtF_eq]
    cases l with
    | succ l => rw [normalizeAuxF, ih, normalizeAux]
    | imax l₁ l₂ => rw [normalizeAuxF, ih, normalizeAux]
    | max l₁ l₂ =>
      rw [normalizeAuxF, ih, hlt, mergeSortF_eq, mergeOffsetsF_eq, normalizeAux, normArgs_eq,
        normArgs_eq]
    | zero => simp [normalizeAuxF, normalizeAux]
    | param p => simp [normalizeAuxF, normalizeAux]

/-- The fuel of `normalizeK`. -/
def normFuel : Nat := 1024

/-- `RawLevel.normalize` through its fuel twin. -/
def normalizeK (l : RawLevel ℓ) : RawLevel ℓ := normalizeAuxF normFuel 0 l

theorem normalizeK_eq (l : RawLevel ℓ) : normalizeK l = normalize l :=
  normalizeAuxF_eq _ _ _

end Normalize

end Metalean.Kernel

namespace Metalean.RawLevel

variable {ℓ : Nat}

open Kernel

/-- The valuations at which `decEquivK` compares two levels whose normal forms differ: every
parameter `0`, `1` or `2`, parameter `p` at `p` and at `p + 1`. -/
def testVals : List (Param ℓ → Nat) :=
  [fun _ => 0, fun _ => 1, fun _ => 2, fun p => p.val, fun p => p.val + 1]

/-- Two levels whose values differ at a valuation are not equivalent. -/
theorem not_equiv_of_eval_ne {l₁ l₂ : RawLevel ℓ} {ν : Param ℓ → Nat}
    (h : l₁.eval ν ≠ l₂.eval ν) : ¬ l₁ ≈ l₂ :=
  fun he => h (he.eval ν)

/-- A syntactic test that a level is positive at every valuation: a successor, a `max` with a
positive argument, an `imax` with a positive second argument. -/
def neverZero : RawLevel ℓ → Bool
  | succ _ => true
  | max l₁ l₂ => neverZero l₁ || neverZero l₂
  | imax _ l₂ => neverZero l₂
  | _ => false

theorem eval_ne_zero_of_neverZero {l : RawLevel ℓ} (h : neverZero l = true)
    (ν : Param ℓ → Nat) : l.eval ν ≠ 0 := by
  induction l with
  | zero => simp [neverZero] at h
  | param => simp [neverZero] at h
  | succ l _ => simp [eval]
  | max l₁ l₂ ih₁ ih₂ =>
    simp only [neverZero, Bool.or_eq_true] at h
    simp only [eval]
    rcases h with h | h
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (ih₁ h)) (Nat.le_max_left _ _))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (ih₂ h)) (Nat.le_max_right _ _))
  | imax l₁ l₂ _ ih₂ =>
    simp only [neverZero] at h
    simp only [eval, Nat.imax, ih₂ h, ↓reduceIte]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (ih₂ h)) (Nat.le_max_right _ _))

/-- `imax a b` rewritten to `max a b` wherever `b` is never zero (`neverZero`). Upstream's
`normalize` keeps such an `imax`, so two equivalent levels, one with `imax` and one with `max`
(`imax (max 1 u) (max 1 u)` and `max 1 u`), have different normal forms. -/
def simpImax : RawLevel ℓ → RawLevel ℓ
  | succ l => succ (simpImax l)
  | max l₁ l₂ => max (simpImax l₁) (simpImax l₂)
  | imax l₁ l₂ =>
    if neverZero (simpImax l₂) then max (simpImax l₁) (simpImax l₂)
    else imax (simpImax l₁) (simpImax l₂)
  | l => l

theorem eval_simpImax (l : RawLevel ℓ) (ν : Param ℓ → Nat) : (simpImax l).eval ν = l.eval ν := by
  induction l with
  | zero => rfl
  | param => rfl
  | succ l ih => simp only [simpImax, eval, ih]
  | max l₁ l₂ ih₁ ih₂ => simp only [simpImax, eval, ih₁, ih₂]
  | imax l₁ l₂ ih₁ ih₂ =>
    simp only [simpImax]
    split
    · rename_i h
      have h0 := eval_ne_zero_of_neverZero h ν
      rw [ih₂] at h0
      simp only [eval, ih₁, ih₂, Nat.imax, h0, ↓reduceIte]
    · simp only [eval, ih₁, ih₂]

theorem simpImax_equiv (l : RawLevel ℓ) : simpImax l ≈ l :=
  Equiv.of_eval fun ν => eval_simpImax l ν

/-- A decision of `≈`: the normal forms (`normalizeK`) of the levels after `simpImax` compared
syntactically, then those of the levels themselves; if both differ, the values at the valuations
of `testVals`; if these agree, upstream's `decEquiv` (whose `normalForm` the kernel evaluates
only through well-founded recursion). -/
def decEquivK (l₁ l₂ : RawLevel ℓ) : Bool :=
  normalizeK (simpImax l₁) == normalizeK (simpImax l₂) || normalizeK l₁ == normalizeK l₂ ||
    (testVals.all (fun ν => l₁.eval ν == l₂.eval ν) && decEquiv l₁ l₂)

theorem decEquivK_iff (l₁ l₂ : RawLevel ℓ) : decEquivK l₁ l₂ = true ↔ l₁ ≈ l₂ := by
  simp only [decEquivK, Bool.or_eq_true, Bool.and_eq_true, decEquiv_iff, normalizeK_eq,
    beq_iff_eq]
  constructor
  · rintro ((h | h) | ⟨-, h⟩)
    · exact (simpImax_equiv l₁).symm.trans
        ((normalize_equiv _).symm.trans (h ▸ normalize_equiv _) |>.trans (simpImax_equiv l₂))
    · exact (normalize_equiv l₁).symm.trans (h ▸ normalize_equiv l₂)
    · exact h
  · intro h
    refine Or.inr ⟨List.all_eq_true.mpr fun ν _ => ?_, h⟩
    rw [beq_iff_eq]
    exact h.eval ν

/-- `l₁ ≤ l₂` holds iff `max l₁ l₂ ≈ l₂`. -/
theorem le_iff_max_equiv (l₁ l₂ : RawLevel ℓ) : l₁ ≤ l₂ ↔ l₁.max l₂ ≈ l₂ := by
  constructor
  · intro h
    exact Equiv.of_eval fun ν => by simp [eval, Nat.max_eq_right (h ν)]
  · intro h ν
    have := h.eval ν
    simp only [eval] at this
    rw [← this]
    exact Nat.le_max_left _ _

/-- A decision of `≤` through `decEquivK`. -/
def decLeK (l₁ l₂ : RawLevel ℓ) : Bool := decEquivK (l₁.max l₂) l₂

theorem decLeK_iff (l₁ l₂ : RawLevel ℓ) : decLeK l₁ l₂ = true ↔ l₁ ≤ l₂ := by
  rw [decLeK, decEquivK_iff, le_iff_max_equiv]

end Metalean.RawLevel

namespace Metalean

variable {ℓ : Nat}

/-- Equality of levels decided through `RawLevel.decEquivK`. -/
instance (priority := high) Level.decEqK : DecidableEq (Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    decidable_of_iff (RawLevel.decEquivK a b = true)
      ⟨fun h => Quotient.sound ((RawLevel.decEquivK_iff a b).1 h),
        fun h => (RawLevel.decEquivK_iff a b).2 (Quotient.exact h)⟩

/-- The order of levels decided through `RawLevel.decLeK`. -/
instance (priority := high) Level.decLeK : DecidableLE (Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    decidable_of_iff (RawLevel.decLeK a b = true) (RawLevel.decLeK_iff a b)

namespace Inductive

variable {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)

instance (priority := high) LevelOK.instDecidableK (l : Level ι.nlevels) :
    Decidable (I.LevelOK l) := by
  unfold Inductive.LevelOK
  infer_instance

instance (priority := high) Subsingleton.instDecidableK : Decidable I.Subsingleton :=
  decidable_of_iff _ (subsingleton_iff I).symm

instance (priority := high) LargeElim.instDecidableK : Decidable I.LargeElim := by
  unfold LargeElim
  infer_instance

instance (priority := high) RecAllowed.instDecidableK (l : Level ℓ) :
    Decidable (I.RecAllowed l) := by
  unfold Inductive.RecAllowed
  infer_instance

/-- `IsStructure.instDecidable` with `LargeElim` decided by `LargeElim.instDecidableK`. -/
instance (priority := high) IsStructure.instDecidableK (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Decidable (I.IsStructure s c) :=
  decidable_of_iff
    ((∀ other : Fin ι.nsorts, other = s) ∧ (∀ other : Fin (ι.nctors s), other = c) ∧
      (∀ _ : Fin (ι.nindices s), False) ∧ (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧
      I.LargeElim)
    ⟨fun ⟨hs, hc, hi, hf, hl⟩ => ⟨hs, hc, ⟨hi⟩, ⟨hf⟩, hl⟩,
      fun h => ⟨h.sort_unique, h.ctor_unique, h.no_indices.elim, h.no_recursive.elim,
        h.largeElim⟩⟩

end Inductive

end Metalean

/-! ## Tests: the kernel evaluates the instances -/

namespace Metalean.Kernel.Test
example : (Level.zero : Level 0) = Level.zero := by decide +kernel
example : (Level.one : Level 1) = Level.one := by decide +kernel
example : ((Level.param 0 : Level 1).succ) = (Level.param 0).succ := by decide +kernel
example : ((Level.one).imax Level.one : Level 0) = Level.one := by decide +kernel
example : ((Level.param 0 : Level 2).max (Level.param 1)) = (Level.param 1).max (Level.param 0) := by
  decide +kernel
example : (Level.one : Level 1) ≤ (Level.param 0).succ := by decide +kernel
example : ¬ ((Level.param 0 : Level 1) ≤ Level.zero) := by decide +kernel
example : ¬ ((Level.one : Level 0) = Level.zero) := by decide +kernel
end Metalean.Kernel.Test

/-! ## Tests: `imax` with a positive second argument -/

namespace Metalean.Kernel.Test
example : (Level.imax (Level.max .one (.param 0)) (Level.max .one (.param 0)) : Level 1) =
    Level.max .one (.param 0) := by decide +kernel
example : (Level.imax .one (Level.max .one (.param 0)) : Level 1) = Level.max .one (.param 0) := by
  decide +kernel
example : (Level.imax (.param 0) (Level.max .one (.param 0)) : Level 1) =
    Level.max .one (.param 0) := by decide +kernel
example : (Level.imax (.param 0) (.param 0) : Level 1) ≠ Level.max .one (.param 0) := by
  decide +kernel
end Metalean.Kernel.Test
