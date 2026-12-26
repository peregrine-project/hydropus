module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Universes in the style of structural set theory, and inaccessible cardinals

A universe is a small family `El : U → Type u` whose class of small types contains the natural
numbers, the subobject classifier (`Prop`, with its truth values) and is closed under `Σ` and `Π`,
up to equivalence (Streicher, *Universes in toposes*, read in `Type u`). No membership, rank or
cardinal occurs in the definition.

* `Universe.exists_inaccessible`: the small types of a universe are those below an inaccessible.
* `Universe.exists_of_inaccessible`: every inaccessible gives a universe.
* `nonempty_tower_iff`: an ω-tower of universes exists iff there is a strictly increasing
  sequence of inaccessible cardinals.
* `typeUniverse`: `Type u` is a universe in `Type (u+1)`, with no axiom beyond Lean's.
* `three_inaccessibles`: each finite number of levels is available without a new axiom.

The file imports Mathlib only.
-/

@[expose] public section

universe u

open Cardinal Set

namespace Metalean.StructSemantics.StructuralSet

/-- A universe: a generic family of small types. -/
structure Universe : Type (u + 1) where
  U : Type u
  El : U → Type u
  nat : ∃ c, Nonempty (El c ≃ ULift.{u} ℕ)
  prop : ∃ c, Nonempty (El c ≃ ULift.{u} Prop)
  proof : ∀ p : Prop, ∃ c, Nonempty (El c ≃ ULift.{u} (PLift p))
  sigma : ∀ (a : U) (B : El a → U), ∃ c, Nonempty (El c ≃ Σ x, El (B x))
  pi : ∀ (a : U) (B : El a → U), ∃ c, Nonempty (El c ≃ ∀ x, El (B x))

namespace Universe

variable (E : Universe.{u})

/-- A type is small if it is equivalent to the decoding of a code. -/
def Small (X : Type u) : Prop := ∃ c, Nonempty (E.El c ≃ X)

theorem small_congr {X Y : Type u} (h : E.Small X) (e : X ≃ Y) : E.Small Y :=
  let ⟨c, ⟨f⟩⟩ := h; ⟨c, ⟨f.trans e⟩⟩

theorem small_sigma {X : Type u} {B : X → Type u} (hX : E.Small X) (hB : ∀ x, E.Small (B x)) :
    E.Small (Σ x, B x) := by
  obtain ⟨a, ⟨e⟩⟩ := hX
  choose b hb using hB
  exact E.small_congr (E.sigma a fun x => b (e x))
    (Equiv.sigmaCongr e fun x => (hb (e x)).some)

theorem small_arrow {X Y : Type u} (hX : E.Small X) (hY : E.Small Y) : E.Small (X → Y) := by
  obtain ⟨a, ⟨e⟩⟩ := hX
  obtain ⟨b, ⟨f⟩⟩ := hY
  exact E.small_congr (E.pi a fun _ => b) (e.arrowCongr f)

/-- Subtypes of small types are small: the truth values are small and `Σ` preserves smallness. -/
theorem small_of_injective {X Y : Type u} (hY : E.Small Y) (f : X → Y)
    (hf : Function.Injective f) : E.Small X :=
  E.small_congr (E.small_sigma hY fun y => E.proof (y ∈ range f))
    { toFun := fun p => p.2.down.down.choose
      invFun := fun x => ⟨f x, ⟨⟨⟨x, rfl⟩⟩⟩⟩
      left_inv := by
        rintro ⟨y, ⟨⟨h⟩⟩⟩
        exact Sigma.ext h.choose_spec (Subsingleton.helim
          (congrArg (fun z => ULift.{u} (PLift (z ∈ range f))) h.choose_spec) _ _)
      right_inv := fun x => hf (Exists.choose_spec (⟨x, rfl⟩ : ∃ z, f z = f x)) }

theorem small_of_le {X Y : Type u} (hY : E.Small Y) (h : #X ≤ #Y) : E.Small X := by
  obtain ⟨f⟩ := h
  exact E.small_of_injective hY f f.injective

/-- The least cardinal that is not small. -/
noncomputable def bound : Cardinal.{u} := sInf {c | ¬ E.Small c.out}

theorem not_small_bound : ¬ E.Small E.bound.out := by
  apply csInf_mem (s := {c : Cardinal.{u} | ¬ E.Small c.out})
  refine ⟨2 ^ #(Σ a, E.El a), fun ⟨a, ⟨e⟩⟩ => ?_⟩
  have h : #(E.El a) = 2 ^ #(Σ a, E.El a) := (Cardinal.mk_congr e).trans (mk_out _)
  have hle : #(E.El a) ≤ #(Σ a, E.El a) :=
    mk_le_of_injective (f := fun x => (⟨a, x⟩ : Σ a, E.El a)) sigma_mk_injective
  exact absurd (h ▸ hle) (not_le.2 (cantor _))

theorem small_iff (X : Type u) : E.Small X ↔ #X < E.bound := by
  constructor
  · intro h
    by_contra hc
    refine E.not_small_bound (E.small_of_le h ?_)
    rw [mk_out]
    exact not_lt.1 hc
  · intro h
    by_contra hX
    have : E.bound ≤ #X :=
      csInf_le' (s := {c : Cardinal.{u} | ¬ E.Small c.out})
        fun hs => hX (E.small_congr hs outMkEquiv)
    exact absurd h (not_lt.2 this)

theorem bound_isInaccessible : E.bound.IsInaccessible := by
  have hω : ℵ₀ < E.bound := by simpa using (E.small_iff _).1 E.nat
  refine ⟨hω, ?_, ?_⟩
  · -- regularity, from closure under `Σ`
    rw [← Ordinal.cof_toType, Order.le_cof_iff]
    intro s hs
    by_contra hlt
    have hi : ∀ a : s, E.Small (Iic (a : E.bound.ord.ToType)) := fun a => by
      rw [E.small_iff, ← Set.insert_Iio]
      refine lt_of_le_of_lt mk_insert_le (add_lt_of_lt hω.le ?_ (one_lt_aleph0.trans hω))
      simpa using mk_Iio_lt (a : E.bound.ord.ToType) (by simp)
    have hT : E.Small E.bound.ord.ToType := by
      refine E.small_of_le (E.small_sigma ((E.small_iff _).2 (not_le.1 hlt)) hi) ?_
      refine mk_le_of_surjective (f := fun p => p.2.1) fun x => ?_
      obtain ⟨a, ha, hxa⟩ := hs x
      exact ⟨⟨⟨a, ha⟩, ⟨x, hxa⟩⟩, rfl⟩
    exact lt_irrefl E.bound (by simpa using (E.small_iff _).1 hT)
  · -- strong limit, from closure under `Π` and the smallness of `Prop`
    intro x hx
    have h2 : E.Small (ULift.{u} Prop) := E.prop
    have := (E.small_iff _).1 (E.small_arrow ((E.small_iff x.out).2 (by rwa [mk_out])) h2)
    rwa [← power_def, mk_out, mk_uLift, mk_fintype, Fintype.card_prop, lift_natCast] at this

/-- The small types of a universe are the types below an inaccessible cardinal. -/
theorem exists_inaccessible :
    ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ ∀ X : Type u, E.Small X ↔ #X < κ :=
  ⟨E.bound, E.bound_isInaccessible, E.small_iff⟩

/-- Every inaccessible cardinal gives a universe with that many codes. -/
theorem exists_of_inaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    ∃ E : Universe.{u}, #E.U = κ ∧ ∀ X : Type u, E.Small X ↔ #X < κ := by
  let El : κ.ord.ToType → Type u := fun a => Iio a
  have hEl : ∀ a, #(El a) < κ := fun a => by
    simpa [El] using mk_Iio_lt a (by simp)
  have hsmall : ∀ X : Type u, #X < κ → ∃ a, Nonempty (El a ≃ X) := fun X hX => by
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (α := κ.ord.ToType) (· < ·) (o := (#X).ord)
      (by rw [Ordinal.type_toType]; exact ord_lt_ord.2 hX)
    refine ⟨a, Cardinal.eq.1 ?_⟩
    have := Ordinal.card_typein (r := ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)) a
    rw [ha, card_ord] at this
    exact this.symm
  refine ⟨{
    U := κ.ord.ToType
    El := El
    nat := hsmall _ (by simpa using hκ.aleph0_lt)
    prop := hsmall _ (by simpa using hκ.nat_lt 2)
    proof := fun p => hsmall _ (lt_of_le_of_lt (le_one_iff_subsingleton.2 inferInstance)
      (one_lt_aleph0.trans hκ.aleph0_lt))
    sigma := fun a B => hsmall _ (by
      rw [mk_sigma]
      exact sum_lt_of_isRegular hκ.isRegular (hEl a) fun x => hEl (B x))
    pi := fun a B => hsmall _ (by
      have hS : #(Σ x, El (B x)) < κ := by
        rw [mk_sigma]
        exact sum_lt_of_isRegular hκ.isRegular (hEl a) fun x => hEl (B x)
      refine lt_of_le_of_lt (mk_le_of_injective (f := fun (g : ∀ x, El (B x)) x =>
        (⟨x, g x⟩ : Σ x, El (B x))) fun g g' h => funext fun x => ?_) ?_
      · exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h x)).2
      rw [← power_def]
      calc #(Σ x, El (B x)) ^ #(El a)
          ≤ (2 ^ #(Σ x, El (B x))) ^ #(El a) := power_le_power_right (cantor _).le
        _ = 2 ^ (#(Σ x, El (B x)) * #(El a)) := (power_mul).symm
        _ < κ := hκ.isStrongPrelimit (mul_lt_of_lt hκ.aleph0_lt.le hS (hEl a))) },
    mk_ord_toType κ, fun X => ⟨fun ⟨a, ⟨e⟩⟩ => Cardinal.mk_congr e ▸ hEl a, hsmall X⟩⟩

end Universe

/-- An ω-tower of universes: each is small in the next and included in it. -/
structure Tower : Type (u + 1) where
  level : ℕ → Universe.{u}
  univ_small : ∀ k, (level (k + 1)).Small (level k).U
  cumulative : ∀ k (X : Type u), (level k).Small X → (level (k + 1)).Small X

/-- A tower of universes is a strictly increasing sequence of inaccessibles. -/
theorem nonempty_tower_iff :
    Nonempty Tower.{u} ↔
      ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible := by
  constructor
  · rintro ⟨T⟩
    refine ⟨fun k => (T.level k).bound, strictMono_nat_of_lt_succ fun k => ?_,
      fun k => (T.level k).bound_isInaccessible⟩
    have hle : (T.level k).bound ≤ (T.level (k + 1)).bound := by
      by_contra h
      have := T.cumulative k (T.level (k + 1)).bound.out
        (((T.level k).small_iff _).2 (by rw [mk_out]; exact not_le.1 h))
      exact (T.level (k + 1)).not_small_bound this
    refine lt_of_le_of_ne hle fun h => ?_
    -- equal levels would give a universe that contains its own type of codes
    have hU : (T.level k).Small (T.level k).U :=
      ((T.level k).small_iff _).2 (lt_of_lt_of_eq
        (((T.level (k + 1)).small_iff _).1 (T.univ_small k)) h.symm)
    have hS := (T.level k).small_sigma hU (B := (T.level k).El) fun a => ⟨a, ⟨Equiv.refl _⟩⟩
    obtain ⟨a, ⟨e⟩⟩ := (T.level k).small_arrow hS (T.level k).prop
    have hle' : #((Σ a, (T.level k).El a) → ULift.{u} Prop) ≤ #(Σ a, (T.level k).El a) :=
      (Cardinal.mk_congr e).symm.le.trans
        (mk_le_of_injective (f := fun x => (⟨a, x⟩ : Σ a, (T.level k).El a)) sigma_mk_injective)
    rw [← power_def, mk_uLift, mk_fintype, Fintype.card_prop, lift_natCast] at hle'
    exact absurd hle' (not_le.2 (cantor _))
  · rintro ⟨κ, hκ, hi⟩
    choose E hU hE using fun k => Universe.exists_of_inaccessible (hi k)
    refine ⟨⟨E, fun k => ?_, fun k X hX => ?_⟩⟩
    · rw [hE, hU]
      exact hκ (Nat.lt_succ_self k)
    · rw [hE] at hX ⊢
      exact hX.trans (hκ (Nat.lt_succ_self k))

/-- `Type u` is a universe in `Type (u+1)`. -/
def typeUniverse : Universe.{u + 1} where
  U := Type u
  El X := ULift.{u + 1} X
  nat := ⟨ULift.{u} ℕ, ⟨Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)⟩⟩
  prop := ⟨ULift.{u} Prop, ⟨Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)⟩⟩
  proof p := ⟨ULift.{u} (PLift p), ⟨Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)⟩⟩
  sigma a B := ⟨Σ x : a, B ⟨x⟩,
    ⟨Equiv.ulift.trans (Equiv.sigmaCongr Equiv.ulift.symm fun _ => Equiv.ulift.symm)⟩⟩
  pi a B := ⟨∀ x : a, B ⟨x⟩,
    ⟨Equiv.ulift.trans (Equiv.piCongr Equiv.ulift.symm fun _ => Equiv.ulift.symm)⟩⟩

/-- Three levels need no axiom; the same proof gives any fixed finite number. -/
theorem three_inaccessibles :
    ∃ a b c : Cardinal.{3}, a < b ∧ b < c ∧
      a.IsInaccessible ∧ b.IsInaccessible ∧ c.IsInaccessible :=
  ⟨Cardinal.univ.{0, 3}, Cardinal.univ.{1, 3}, Cardinal.univ.{2, 3},
    lt_univ'.2 ⟨Cardinal.univ.{0, 1}, by rw [Cardinal.lift_univ]⟩,
    lt_univ'.2 ⟨Cardinal.univ.{1, 2}, by rw [Cardinal.lift_univ]⟩,
    IsInaccessible.univ, IsInaccessible.univ, IsInaccessible.univ⟩


end Metalean.StructSemantics.StructuralSet
