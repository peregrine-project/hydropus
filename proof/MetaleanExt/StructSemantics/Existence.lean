module

public import Mathlib.SetTheory.Cardinal.Regular
public import MetaleanExt.StructSemantics.Model
public import MetaleanExt.StructSemantics.Universe

/-!
# Existence of a structural set model from a tower of inaccessibles

`exists_model`: a strictly increasing sequence `κ` of inaccessible cardinals gives a
`StructModel`. Codes of level `n + 1` are pairs in `κ n`; the first component gives the
decoding (an initial segment of `κ n`) and the second a tag, which makes the `Π`-codes that are
no propositions injective. Codes of level `0` are truth values. The sequence is a hypothesis;
no axiom is declared. `Universe.lean` relates it to a tower of universes (`nonempty_tower_iff`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe u
open Cardinal Set

section cardinals

variable {κ : Cardinal.{u}}

theorem small_code (X : Type u) (hX : #X < κ) :
    ∃ a : κ.ord.ToType, Nonempty (Iio a ≃ X) := by
  obtain ⟨a, ha⟩ := Ordinal.typein_surj (α := κ.ord.ToType) (· < ·) (o := (#X).ord)
    (by rw [Ordinal.type_toType]; exact ord_lt_ord.2 hX)
  refine ⟨a, Cardinal.eq.1 ?_⟩
  have := Ordinal.card_typein (r := ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop)) a
  rw [ha, card_ord] at this
  exact this.symm

theorem mk_below (a : κ.ord.ToType) : #(Iio a) < κ := by
  simpa using mk_Iio_lt a (by simp)

theorem arrow_lt (hκ : κ.IsInaccessible) {A B : Type u} (hA : #A < κ) (hB : #B < κ) :
    #(A → B) < κ := by
  rw [← power_def]
  calc #B ^ #A ≤ (2 ^ #B) ^ #A := power_le_power_right (cantor _).le
    _ = 2 ^ (#B * #A) := (power_mul).symm
    _ < κ := hκ.isStrongPrelimit (mul_lt_of_lt hκ.aleph0_lt.le hB hA)

theorem arrow_le (hκ : κ.IsInaccessible) {A B : Type u} (hA : #A < κ) (hB : #B ≤ κ) :
    #(A → B) ≤ κ := by
  obtain ⟨e⟩ : Nonempty (B ↪ κ.ord.ToType) :=
    (Cardinal.le_def _ _).1 (by rw [mk_ord_toType]; exact hB)
  have hb : ∀ f : A → B, ∃ a : κ.ord.ToType, ∀ x, e (f x) < a := by
    intro f
    by_contra h
    push Not at h
    have hc : IsCofinal (range fun x => e (f x)) := fun a =>
      let ⟨x, hx⟩ := h a; ⟨_, ⟨x, rfl⟩, hx⟩
    have := (Order.cof_le hc).trans mk_range_le
    rw [Ordinal.cof_toType, hκ.isRegular.cof_ord] at this
    exact absurd this (not_le.2 hA)
  choose b hb using hb
  let F : (A → B) → Σ a : κ.ord.ToType, (A → Iio a) := fun f => ⟨b f, fun x => ⟨e (f x), hb f x⟩⟩
  have hF : Function.Injective F := fun f f' h => funext fun x => e.injective
    (congrArg (fun p : Σ a : κ.ord.ToType, (A → Iio a) => (p.2 x).1) h)
  refine (mk_le_of_injective hF).trans ?_
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) fun a => (arrow_lt hκ hA ?_).le).trans ?_
  · simpa using mk_Iio_lt a (by simp)
  · rw [sum_const', mk_ord_toType, mul_eq_self hκ.aleph0_lt.le]

theorem sigma_le (hω : ℵ₀ ≤ κ) {I : Type u} {F : I → Type u} (hI : #I ≤ κ)
    (hF : ∀ i, #(F i) ≤ κ) : #(Σ i, F i) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) hF).trans ?_
  rw [sum_const']
  exact (mul_le_mul' hI le_rfl).trans (mul_eq_self hω).le

end cardinals

namespace Tower

variable (κ : ℕ → Cardinal.{u})

/-- The carrier of level `n + 1`. -/
abbrev K (n : ℕ) : Type u := (κ n).ord.ToType

/-- Codes: truth values at level `0`, pairs (decoding, tag) at level `n + 1`. -/
def U : ℕ → Type u
  | 0 => ULift.{u} Prop
  | n + 1 => K κ n × K κ n

/-- Decoding. -/
def El : {ℓ : ℕ} → U κ ℓ → Type u
  | 0, p => ULift.{u} (PLift (ULift.down (α := Prop) p))
  | _ + 1, c => Iio c.1

variable {κ}

theorem el_zero_subsingleton (p : U κ 0) : Subsingleton (El κ p) :=
  inferInstanceAs (Subsingleton (ULift.{u} (PLift (ULift.down (α := Prop) p))))

variable (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

theorem aleph0_le (n : ℕ) : ℵ₀ ≤ κ n := (hi n).aleph0_lt.le

theorem mk_El_lt {ℓ m : ℕ} (h : ℓ ≤ m + 1) (A : U κ ℓ) : #(El κ A) < κ m := by
  cases ℓ with
  | zero =>
    have := el_zero_subsingleton A
    exact lt_of_le_of_lt (le_one_iff_subsingleton.2 this)
      (one_lt_aleph0.trans_le (aleph0_le hm hi m))
  | succ j => exact (mk_below (κ := κ j) A.1).trans_le (hm.monotone (by omega))

theorem mk_U_le {ℓ m : ℕ} (h : ℓ ≤ m + 1) : #(U κ ℓ) ≤ κ m := by
  cases ℓ with
  | zero =>
    exact ((lt_aleph0_of_finite (ULift.{u} Prop)).le).trans (aleph0_le hm hi m)
  | succ j =>
    change #(K κ j × K κ j) ≤ κ m
    rw [mk_prod, lift_id, mk_ord_toType, mul_eq_self (aleph0_le hm hi j)]
    exact hm.monotone (by omega)

theorem mk_U_lt (ℓ : ℕ) : #(U κ ℓ) < κ ℓ := by
  cases ℓ with
  | zero => exact (lt_aleph0_of_finite (ULift.{u} Prop)).trans_le (aleph0_le hm hi 0)
  | succ j => exact (mk_U_le hm hi (le_refl _)).trans_lt (hm j.lt_succ_self)

theorem levels_le {d : PiData (U κ) (El κ)} {m : ℕ} (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    d.l₁ ≤ m + 1 ∧ d.l₂ ≤ m + 1 := by
  have h2 : d.l₂ ≠ 0 := by intro h0; rw [h0, Nat.imax_zero_right] at h; omega
  rw [Nat.imax_eq_max h2] at h
  have h' : max d.l₁ d.l₂ = m + 1 := h
  omega

theorem mk_pi_lt (d : PiData (U κ) (El κ)) {m : ℕ} (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    #(∀ x, El κ (d.B x)) < κ m := by
  obtain ⟨h1, h2⟩ := levels_le hm hi h
  have hA := mk_El_lt hm hi h1 d.A
  have hS : #(Σ x, El κ (d.B x)) < κ m := by
    rw [mk_sigma]
    exact sum_lt_of_isRegular (hi _).isRegular hA fun x => mk_El_lt hm hi h2 _
  exact lt_of_le_of_lt (mk_le_of_injective (f := fun (g : ∀ x, El κ (d.B x)) x =>
    (⟨x, g x⟩ : Σ x, El κ (d.B x))) fun g g' e => funext fun x =>
      eq_of_heq (Sigma.mk.inj_iff.1 (congrFun e x)).2) (arrow_lt (hi _) hA hS)

/-- The `Π`-data of level `m + 1`. -/
abbrev D (m : ℕ) : Type u := {d : PiData (U κ) (El κ) // Nat.imax d.l₁ d.l₂ = m + 1}

theorem mk_D_le (m : ℕ) : #(D (κ := κ) m) ≤ κ m := by
  have hω := aleph0_le hm hi m
  let F : D (κ := κ) m → Σ l₁ : ULift.{u} (Fin (m + 2)), Σ l₂ : ULift.{u} (Fin (m + 2)),
      Σ A : U κ l₁.down, (El κ A → U κ l₂.down) := fun d =>
    ⟨⟨⟨d.1.l₁, by have := (levels_le hm hi d.2).1; omega⟩⟩,
      ⟨⟨d.1.l₂, by have := (levels_le hm hi d.2).2; omega⟩⟩, d.1.A, d.1.B⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨a, b, A, B⟩, h⟩ ⟨⟨a', b', A', B'⟩, h'⟩ e
    simp only [F, Sigma.mk.inj_iff] at e
    obtain ⟨e1, e2⟩ := e
    have ea : a = a' := by
      have := congrArg (fun x : ULift.{u} (Fin (m + 2)) => x.down.val) e1; simpa using this
    subst ea
    have e2' := eq_of_heq e2
    simp only [Sigma.mk.inj_iff] at e2'
    obtain ⟨e3, e4⟩ := e2'
    have eb : b = b' := by
      have := congrArg (fun x : ULift.{u} (Fin (m + 2)) => x.down.val) e3; simpa using this
    subst eb
    have e4' := eq_of_heq e4
    simp only [Sigma.mk.inj_iff] at e4'
    obtain ⟨rfl, e5⟩ := e4'
    cases eq_of_heq e5
    rfl
  have hfin : ∀ k : ℕ, #(ULift.{u} (Fin k)) ≤ κ m := fun k =>
    (lt_aleph0_of_finite _).le.trans hω
  refine (mk_le_of_injective hF).trans (sigma_le hω (hfin _) fun l₁ =>
    sigma_le hω (hfin _) fun l₂ => sigma_le hω (mk_U_le hm hi (by omega)) fun A => ?_)
  exact arrow_le (hi m) (mk_El_lt hm hi (by omega) A) (mk_U_le hm hi (by omega))

end Tower

namespace Tower

variable (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- The tags of the `Π`-data of level `m + 1`. -/
noncomputable def tag (m : ℕ) : D (κ := κ) m ↪ K κ m :=
  Classical.choice ((Cardinal.le_def _ _).1 (by simpa [K] using mk_D_le hm hi m))

theorem hcode (d : PiData (U κ) (El κ)) (m : ℕ) (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    ∃ a : K κ m, Nonempty (Iio a ≃ ∀ x, El κ (d.B x)) :=
  small_code _ (mk_pi_lt hm hi d h)

/-- The decoding component of a `Π`-code of level `m + 1`. -/
noncomputable def piA (d : PiData (U κ) (El κ)) (m : ℕ) (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    K κ m :=
  Classical.choose (hcode κ hm hi d m h)

/-- `Π`-codes. -/
noncomputable def piAt : ∀ (k : ℕ) (d : PiData (U κ) (El κ)), Nat.imax d.l₁ d.l₂ = k → U κ k
  | 0 => fun d _ => (⟨∀ x, Nonempty (El κ (d.B x))⟩ : ULift.{u} Prop)
  | m + 1 => fun d h => ((piA κ hm hi d m h, tag κ hm hi m ⟨d, h⟩) : K κ m × K κ m)

noncomputable def piAtE (k : ℕ) (d : PiData (U κ) (El κ)) (h : Nat.imax d.l₁ d.l₂ = k) :
    El κ (piAt κ hm hi k d h) ≃ ∀ x, El κ (d.B x) := by
  cases k with
  | zero =>
    obtain ⟨l₁, l₂, A, B⟩ := d
    have hl : l₂ = 0 := by
      by_contra h2; exact ModelCore.imax_ne_zero h2 h
    subst hl
    have : ∀ x, Subsingleton (El κ (B x)) := fun x => el_zero_subsingleton _
    exact @equivOfSubsingletonOfSubsingleton _ _
      (inferInstanceAs (Subsingleton (ULift.{u} (PLift _)))) (by infer_instance)
      (fun p x => Classical.choice (p.down.down x)) (fun g => ⟨⟨fun x => ⟨g x⟩⟩⟩)
  | succ m => exact (Classical.choose_spec (hcode κ hm hi d m h)).some

theorem piAt_sigma (d : PiData (U κ) (El κ)) (k m : ℕ) (hk : Nat.imax d.l₁ d.l₂ = k)
    (hm' : Nat.imax d.l₁ d.l₂ = m + 1) :
    (⟨k, piAt κ hm hi k d hk⟩ : Σ n, U κ n) =
      ⟨m + 1, ((piA κ hm hi d m hm', tag κ hm hi m ⟨d, hm'⟩) : K κ m × K κ m)⟩ := by
  obtain rfl : k = m + 1 := hk.symm.trans hm'
  rfl

theorem hs (n : ℕ) : ∃ s : K κ n, Nonempty (Iio s ≃ U κ n) :=
  small_code (κ := κ n) (U κ n) (mk_U_lt hm hi n)

/-- The universe codes. -/
noncomputable def univA (n : ℕ) : K κ n := Classical.choose (hs κ hm hi n)

end Tower

open Tower in
/-- **The structural set model of a strictly increasing sequence of inaccessibles.** -/
noncomputable def towerModel (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : StructModel.{u} where
  U := U κ
  El := El κ
  univ := fun n => ((univA κ hm hi n, univA κ hm hi n) : K κ n × K κ n)
  univEquiv := fun n => (Classical.choose_spec (hs κ hm hi n)).some
  pi := fun {ℓ ℓ'} A B => piAt κ hm hi (Nat.imax ℓ ℓ') ⟨ℓ, ℓ', A, B⟩ rfl
  piEquiv := fun {ℓ ℓ'} A B => piAtE κ hm hi _ ⟨ℓ, ℓ', A, B⟩ rfl
  prop_subsingleton := el_zero_subsingleton
  propEquiv := Equiv.refl _
  prop_nonempty_iff := fun p =>
    ⟨fun ⟨x⟩ => x.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩
  pi_inj := by
    intro d₁ d₂ h₁ h₂ e
    obtain ⟨m₁, hm₁⟩ : ∃ m, Nat.imax d₁.l₁ d₁.l₂ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ModelCore.imax_ne_zero h₁)
    obtain ⟨m₂, hm₂⟩ : ∃ m, Nat.imax d₂.l₁ d₂.l₂ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ModelCore.imax_ne_zero h₂)
    have e' := (piAt_sigma κ hm hi d₁ _ m₁ rfl hm₁).symm.trans
      (e.trans (piAt_sigma κ hm hi d₂ _ m₂ rfl hm₂))
    have em : m₁ = m₂ := Nat.succ.inj (congrArg Sigma.fst e')
    subst em
    have e2 := eq_of_heq (Sigma.mk.inj_iff.1 e').2
    exact congrArg Subtype.val ((tag κ hm hi m₁).injective (congrArg Prod.snd e2))

/-- **A structural set model from a strictly increasing sequence of inaccessibles.** -/
theorem exists_model (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) : Nonempty StructModel.{u} :=
  ⟨towerModel κ hm hi⟩

/-- A tower of universes gives a structural set model. -/
theorem exists_model_of_tower (T : Nonempty StructuralSet.Tower.{u}) :
    Nonempty StructModel.{u} := by
  obtain ⟨κ, hm, hi⟩ := StructuralSet.nonempty_tower_iff.1 T
  exact exists_model κ hm hi

end Metalean.StructSemantics
