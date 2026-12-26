module

public import MetaleanExt.StructSemantics.ExistenceQuot

/-!
# Small types and indexed W-types

`IW A B src` is the indexed W-type of the metatheory: at an index `x`, a shape `a : A x` and, for
each position `b : B x a`, a subtree at the index `src x a b`. The index type is arbitrary, so
inductive families with large indices are covered.

`SmallModel M` gives codes of level `k + 1` to the types that are small at `k`: the predicate
`Small k` contains the decodings of codes of level `≤ k + 1` and is closed under injections, `Σ`,
`PUnit`, `Fin` and indexed W-types with small shapes and positions. In the model of a tower,
`Small k X` is `#X < κ k` (`towerSmall`); the closure under W-types is the hypothesis `IWBound`.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w u

/-- The indexed W-type. -/
inductive IW {X : Type w} (A : X → Type w) (B : (x : X) → A x → Type w)
    (src : (x : X) → (a : A x) → B x a → X) : X → Type w
  | sup (x : X) (a : A x) (f : (b : B x a) → IW A B src (src x a b)) : IW A B src x

/-- Codes for small types. -/
structure SmallModel (M : StructModel.{w}) where
  Small : Nat → Type w → Prop
  el : ∀ {ℓ k : Nat}, ℓ ≤ k + 1 → ∀ A : M.U ℓ, Small k (M.El A)
  ofInjective : ∀ {k : Nat} {X Y : Type w} (f : X → Y), Function.Injective f → Small k Y →
    Small k X
  sigma : ∀ {k : Nat} {X : Type w} {Y : X → Type w}, Small k X → (∀ x, Small k (Y x)) →
    Small k (Σ x, Y x)
  punit : ∀ k : Nat, Small k PUnit
  fin : ∀ k n : Nat, Small k (ULift (Fin n))
  iw : ∀ {k : Nat} {X : Type w} {A : X → Type w} {B : (x : X) → A x → Type w}
    {src : (x : X) → (a : A x) → B x a → X}, (∀ x, Small k (A x)) → (∀ x a, Small k (B x a)) →
    ∀ x, Small k (IW A B src x)
  code : ∀ {k : Nat} {X : Type w}, Small k X → M.U (k + 1)
  codeEquiv : ∀ {k : Nat} {X : Type w} (h : Small k X), M.El (code h) ≃ X

open Cardinal

/-- The cardinal bound for indexed W-types below an inaccessible. -/
def IWBound (κ : Cardinal.{u}) : Prop :=
  ∀ {X : Type u} {A : X → Type u} {B : (x : X) → A x → Type u}
    {src : (x : X) → (a : A x) → B x a → X}, (∀ x, #(A x) < κ) → (∀ x a, #(B x a) < κ) →
    ∀ x, #(IW A B src x) < κ

namespace Tower

variable (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

theorem sigma_lt {k : ℕ} {X : Type u} {Y : X → Type u} (hX : #X < κ k)
    (hY : ∀ x, #(Y x) < κ k) : #(Σ x, Y x) < κ k := by
  rw [Cardinal.mk_sigma]
  exact Cardinal.sum_lt_lift_of_isRegular (hi k).isRegular (by rw [Cardinal.lift_id]; exact hX) hY

end Tower

open Tower in
/-- The small types of the model of a tower. -/
noncomputable def towerSmall (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hW : ∀ n, IWBound (κ n)) :
    SmallModel (towerModel κ hm hi) where
  Small k X := #X < κ k
  el h A := mk_El_lt hm hi h A
  ofInjective _ hf hY := (Cardinal.mk_le_of_injective hf).trans_lt hY
  sigma hX hY := sigma_lt κ hm hi hX hY
  punit k := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  fin k _ := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  iw hA hB x := hW _ hA hB x
  code {k} {X} h := ((Classical.choose (small_code (κ := κ k) X h),
    Classical.choose (small_code (κ := κ k) X h)) : K κ k × K κ k)
  codeEquiv {k} {X} h := (Classical.choose_spec (small_code (κ := κ k) X h)).some

end Metalean.StructSemantics
