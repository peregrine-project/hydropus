module

public import MetaleanExt.StructSemantics.Existence
public import MetaleanExt.StructSemantics.Quotient

/-!
# Quotient codes in the model of a tower

The quotient of a code has at most the cardinality of the code, so it has a code (`small_code`).
`quotCode` is at the level of the code (at level `0` the quotient of a proposition is the
proposition); `quotCodeM` is at level `max 1 ℓ`, as Metalean's rule `Defeq.quotDF` requires (at
level `0` the quotient of a proposition is a subsingleton with a code of level `1`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe u

open Cardinal Set

namespace Tower

variable (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

theorem quot_small {n : ℕ} (A : U κ (n + 1)) (r : El κ A → El κ A → Prop) :
    #(Quot r) < κ n :=
  (Cardinal.mk_le_of_surjective (Quot.mk_surjective (r := r))).trans_lt
    (mk_El_lt hm hi (le_refl _) A)

theorem quot_small_le {ℓ m : ℕ} (h : ℓ ≤ m + 1) (A : U κ ℓ) (r : El κ A → El κ A → Prop) :
    #(Quot r) < κ m :=
  (Cardinal.mk_le_of_surjective (Quot.mk_surjective (r := r))).trans_lt (mk_El_lt hm hi h A)

/-- Quotient codes at the level of the code (Lean's kernel): at level `0` the quotient of a
proposition is the proposition. -/
noncomputable def quotCode : ∀ (ℓ : ℕ) (A : U κ ℓ), (El κ A → El κ A → Prop) → U κ ℓ
  | 0, A, _ => A
  | n + 1, A, r =>
    let a := Classical.choose (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))
    ((a, a) : K κ n × K κ n)

noncomputable def quotCodeE : ∀ (ℓ : ℕ) (A : U κ ℓ) (r : El κ A → El κ A → Prop),
    El κ (quotCode κ hm hi ℓ A r) ≃ Quot r
  | 0, A, r =>
    have : Subsingleton (El κ A) := el_zero_subsingleton A
    have : Subsingleton (Quot r) :=
      ⟨fun x y => by
        induction x using Quot.ind with
        | mk a =>
          induction y using Quot.ind with
          | mk b => exact congrArg _ (Subsingleton.elim a b)⟩
    @equivOfSubsingletonOfSubsingleton _ _ (el_zero_subsingleton A) this (Quot.mk r)
      (Quot.lift id fun a b _ => Subsingleton.elim a b)
  | n + 1, A, r =>
    (Classical.choose_spec (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))).some

/-- Quotient codes at level `max 1 ℓ` (Metalean's `Defeq.quotDF`). -/
noncomputable def quotCodeM : ∀ (ℓ : ℕ) (A : U κ ℓ), (El κ A → El κ A → Prop) → U κ (max 1 ℓ)
  | 0, A, r =>
    let a := Classical.choose
      (small_code (κ := κ 0) (Quot r) (quot_small_le κ hm hi (m := 0) (by omega) A r))
    ((a, a) : K κ 0 × K κ 0)
  | n + 1, A, r =>
    let a := Classical.choose (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))
    ((a, a) : K κ n × K κ n)

noncomputable def quotCodeME : ∀ (ℓ : ℕ) (A : U κ ℓ) (r : El κ A → El κ A → Prop),
    El κ (quotCodeM κ hm hi ℓ A r) ≃ Quot r
  | 0, A, r =>
    (Classical.choose_spec
      (small_code (κ := κ 0) (Quot r) (quot_small_le κ hm hi (m := 0) (by omega) A r))).some
  | n + 1, A, r =>
    (Classical.choose_spec (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))).some

end Tower

open Tower in
/-- The quotient codes of the model of a tower. -/
noncomputable def towerQuot (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : QuotModel (towerModel κ hm hi) where
  quot := fun {ℓ} A r => quotCode κ hm hi ℓ A r
  quotEquiv := fun {ℓ} A r => quotCodeE κ hm hi ℓ A r
  quotM := fun {ℓ} A r => quotCodeM κ hm hi ℓ A r
  quotEquivM := fun {ℓ} A r => quotCodeME κ hm hi ℓ A r

end Metalean.StructSemantics
