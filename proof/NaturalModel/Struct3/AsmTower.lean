import MetaleanExt.StructSemantics.Existence

/-!
# Assembly codes over the structural tower

The codes of Metalean's structural set model `towerModel κ hm hi` (`StructSemantics/Existence`)
are truth values at level `0` and pairs `(a, t)` in `κ n` at level `n + 1`: `a` gives the
decoding `Iio a`, `t` is a tag. Here the tag of a code of positive level also records a realizer
relation on its decoding. The codes and their decodings are those of the tower
(Metalean's `Tower.U`, `Tower.El`); only the tags of `Π`-codes and universe codes change.

* A tag decodes (through an injection `atag m : Info m ↪ κ m`) to an optional `Π`-datum and a
  relation `Iio a → Λ → Prop`. The relation of a code is `Rel c`.
* A proposition is a truth value with the total relation (`Rel` at level `0`).
* A universe code has the relation `P.univR` (`rel_univ`), a `Π`-code of positive level the
  relation `P.piR` of the relations of domain and family (`rel_pi`). The tag holds the `Π`-datum,
  so the `Π`-codes that are not propositions stay injective (`pi_inj`).

`Λ` is the type of realizers and `P : RealizerAlg Λ` gives the relations of universes and of
`Π`. The realizers must have fewer elements than `κ 0` (`hΛ`); for λ□ terms this is the
countability of `LBTerm`.

The result is a `StructModel` (`asmTower`), so Metalean's interpretation `den`, its soundness
theorem and its rules apply to it unchanged; the relations are the extra structure
`AsmStruct` (`AsmStruct.lean`).
-/

namespace NaturalModel.Struct3

open Metalean.StructSemantics Cardinal Set

universe u

/-- The relations of universes and of `Π`-types, on a type of realizers `Λ`. -/
structure RealizerAlg (Λ : Type) where
  /-- The realizers of an element of a universe (λ□: `□`). -/
  univR : Λ → Prop
  /-- The realizers of a dependent function, given the relations of domain and codomain. -/
  piR : {X : Type u} → {Y : X → Type u} → (X → Λ → Prop) → (∀ x, Y x → Λ → Prop) →
    (∀ x, Y x) → Λ → Prop

namespace AsmTower

open Tower

variable {Λ : Type} (κ : ℕ → Cardinal.{u})

/-- A relation on the decoding of a code `(a, _)`. -/
abbrev RelAt (m : ℕ) : Type u := Σ a : K κ m, (Iio a → Λ → Prop)

/-- The information in a tag: an optional `Π`-datum and a relation. -/
abbrev Info (Λ : Type) (m : ℕ) : Type u := Option (D (κ := κ) m) × RelAt (Λ := Λ) κ m

variable {κ} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} #Λ < κ 0)
include hm hi

theorem mk_rel_lt (hΛ : Cardinal.lift.{u} #Λ < κ 0) (m : ℕ) (a : K κ m) :
    #(Iio a → Λ → Prop) < κ m := by
  have e : (Iio a → Λ → Prop) ≃ (Iio a → ULift.{u} Λ → ULift.{u} Prop) :=
    Equiv.arrowCongr (Equiv.refl _)
      (Equiv.arrowCongr Equiv.ulift.symm Equiv.ulift.symm)
  rw [Cardinal.mk_congr e]
  have hL : #(ULift.{u} Λ) < κ m := by
    rw [Cardinal.mk_uLift]
    exact lt_of_lt_of_le hΛ (hm.monotone (Nat.zero_le m))
  have hP : #(ULift.{u} Prop) < κ m :=
    (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi m)
  exact arrow_lt (hi m) (mk_below a) (arrow_lt (hi m) hL hP)

theorem mk_Info_le (hΛ : Cardinal.lift.{u} #Λ < κ 0) (m : ℕ) : #(Info κ Λ m) ≤ κ m := by
  have hω := aleph0_le hm hi m
  have h1 : #(Option (D (κ := κ) m)) ≤ κ m := by
    rw [Cardinal.mk_option]
    exact add_le_of_le hω (mk_D_le hm hi m) (one_lt_aleph0.le.trans hω)
  have h2 : #(RelAt (Λ := Λ) κ m) ≤ κ m :=
    sigma_le hω (by rw [mk_ord_toType]) fun a => (mk_rel_lt hm hi hΛ m a).le
  rw [Cardinal.mk_prod, lift_id, lift_id]
  exact (mul_le_mul' h1 h2).trans (mul_eq_self hω).le

/-- The tags of level `m + 1`. -/
noncomputable def atag (m : ℕ) : Info κ Λ m ↪ K κ m :=
  Classical.choice ((Cardinal.le_def _ _).1 (by simpa [K] using mk_Info_le hm hi hΛ m))

omit hm hi in
/-- The relation of a decoded tag at a code `(a, _)`. -/
def relOf {m : ℕ} (s : RelAt (Λ := Λ) κ m) (a : K κ m) (x : Iio a) (v : Λ) : Prop :=
  ∃ h : s.1 = a, s.2 ⟨x.1, h ▸ x.2⟩ v

omit hm hi in
theorem relOf_self {m : ℕ} (a : K κ m) (R : Iio a → Λ → Prop) (x : Iio a) (v : Λ) :
    relOf (κ := κ) ⟨a, R⟩ a x v ↔ R x v :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- **The realizer relation of a code.** Total at level `0`; read off the tag at level `m + 1`. -/
noncomputable def Rel : {ℓ : ℕ} → (c : U κ ℓ) → El κ c → Λ → Prop
  | 0, _ => fun _ _ => True
  | m + 1, c => fun x v => ∃ i, atag hm hi hΛ m i = c.2 ∧ relOf i.2 c.1 x v

theorem rel_mk {m : ℕ} (a : K κ m) (o : Option (D (κ := κ) m)) (R : Iio a → Λ → Prop)
    (x : Iio a) (v : Λ) :
    Rel hm hi hΛ (ℓ := m + 1) ((a, atag hm hi hΛ m (o, ⟨a, R⟩)) : K κ m × K κ m) x v ↔ R x v := by
  show (∃ i, atag hm hi hΛ m i = atag hm hi hΛ m (o, ⟨a, R⟩) ∧ relOf i.2 a x v) ↔ _
  constructor
  · rintro ⟨i, hi', h⟩
    obtain rfl := (atag hm hi hΛ m).injective hi'
    exact (relOf_self a R x v).1 h
  · exact fun h => ⟨_, rfl, (relOf_self a R x v).2 h⟩

variable (P : RealizerAlg.{u} Λ)

/-- The `Π`-equivalence of the tower at level `m + 1`. -/
noncomputable def piE (d : PiData (U κ) (El κ)) (m : ℕ) (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    Iio (piA κ hm hi d m h) ≃ ∀ x, El κ (d.B x) :=
  (Classical.choose_spec (hcode κ hm hi d m h)).some

/-- The relation of a `Π`-code of level `m + 1`. -/
noncomputable def piRelAt (d : PiData (U κ) (El κ)) (m : ℕ) (h : Nat.imax d.l₁ d.l₂ = m + 1) :
    Iio (piA κ hm hi d m h) → Λ → Prop :=
  fun f => P.piR (Rel hm hi hΛ d.A) (fun x => Rel hm hi hΛ (d.B x)) (piE hm hi d m h f)

/-- `Π`-codes of the assembly tower. -/
noncomputable def piAt : ∀ (k : ℕ) (d : PiData (U κ) (El κ)), Nat.imax d.l₁ d.l₂ = k → U κ k
  | 0 => fun d _ => (⟨∀ x, Nonempty (El κ (d.B x))⟩ : ULift.{u} Prop)
  | m + 1 => fun d h => ((piA κ hm hi d m h,
      atag hm hi hΛ m (some ⟨d, h⟩, ⟨piA κ hm hi d m h, piRelAt hm hi hΛ P d m h⟩)) :
        K κ m × K κ m)

noncomputable def piAtE (k : ℕ) (d : PiData (U κ) (El κ)) (h : Nat.imax d.l₁ d.l₂ = k) :
    El κ (piAt hm hi hΛ P k d h) ≃ ∀ x, El κ (d.B x) := by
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
  | succ m => exact piE hm hi d m h

theorem piAt_sigma (d : PiData (U κ) (El κ)) (k m : ℕ) (hk : Nat.imax d.l₁ d.l₂ = k)
    (hm' : Nat.imax d.l₁ d.l₂ = m + 1) :
    (⟨k, piAt hm hi hΛ P k d hk⟩ : Σ n, U κ n) =
      ⟨m + 1, ((piA κ hm hi d m hm', atag hm hi hΛ m (some ⟨d, hm'⟩,
        ⟨piA κ hm hi d m hm', piRelAt hm hi hΛ P d m hm'⟩)) : K κ m × K κ m)⟩ := by
  obtain rfl : k = m + 1 := hk.symm.trans hm'
  rfl

/-- The universe codes, with the relation `P.univR`. -/
noncomputable def univAt (n : ℕ) : U κ (n + 1) :=
  ((univA κ hm hi n, atag hm hi hΛ n (none, ⟨univA κ hm hi n, fun _ v => P.univR v⟩)) :
    K κ n × K κ n)

end AsmTower

open AsmTower Tower in
/-- **The assembly tower**: the structural set model of `κ` whose codes of positive level carry
realizer relations (`AsmTower.Rel`). -/
noncomputable def asmTower {Λ : Type} (κ : ℕ → Cardinal.{u}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hΛ : Cardinal.lift.{u} #Λ < κ 0)
    (P : RealizerAlg.{u} Λ) : StructModel.{u} where
  U := U κ
  El := El κ
  univ := univAt hm hi hΛ P
  univEquiv := fun n => (Classical.choose_spec (hs κ hm hi n)).some
  pi := fun {ℓ ℓ'} A B => piAt hm hi hΛ P (Nat.imax ℓ ℓ') ⟨ℓ, ℓ', A, B⟩ rfl
  piEquiv := fun {ℓ ℓ'} A B => piAtE hm hi hΛ P _ ⟨ℓ, ℓ', A, B⟩ rfl
  prop_subsingleton := el_zero_subsingleton
  propEquiv := Equiv.refl _
  prop_nonempty_iff := fun _ => ⟨fun ⟨x⟩ => x.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩
  pi_inj := by
    intro d₁ d₂ h₁ h₂ e
    obtain ⟨m₁, hm₁⟩ : ∃ m, Nat.imax d₁.l₁ d₁.l₂ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ModelCore.imax_ne_zero h₁)
    obtain ⟨m₂, hm₂⟩ : ∃ m, Nat.imax d₂.l₁ d₂.l₂ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (ModelCore.imax_ne_zero h₂)
    have e' := (piAt_sigma hm hi hΛ P d₁ _ m₁ rfl hm₁).symm.trans
      (e.trans (piAt_sigma hm hi hΛ P d₂ _ m₂ rfl hm₂))
    have em : m₁ = m₂ := Nat.succ.inj (congrArg Sigma.fst e')
    subst em
    have e2 := eq_of_heq (Sigma.mk.inj_iff.1 e').2
    have e3 := congrArg Prod.fst ((atag hm hi hΛ m₁).injective (congrArg Prod.snd e2))
    exact congrArg Subtype.val (Option.some.inj e3)

end NaturalModel.Struct3
