import NaturalModel.Struct3.AsmStruct
import MetaleanExt.StructSemantics.NonVacuity

/-!
# Small types, quotients and inductive blocks in the assembly tower

The codes of the assembly tower are those of Metalean's tower, so the constructions over that tower
transfer; only the tags change.

* `asmSmall R0`: the small types (`SmallModel`) of the assembly tower. The code of a small type
  has the relation `fun _ v => R0 v` (`rel_code`): every element is realised by the realizers
  satisfying `R0`. With `R0` the closed final λ□ values this is the coarsest relation that
  realises every constructor value; it gives no information to a case analysis.
* `asmQuot`: quotient codes; a class is realised by the realizers of its representatives
  (`rel_quot`), so `Quot.mk` (erased to the identity) is realised.
* `asmInd R0`: the interpretation of inductive blocks over `asmSmall R0`, with all its rules
  (`blockInterp`, `recIndep`).
* `asm_models_of_extension`, `asm_models_classical`, `asm_models_of_classical_extension`: models
  of every well-formed axiom-free environment, of `ClassicalEnv.E`, and of its axiom-free
  extensions, hence `HeadSound` for them (Metalean's `Models.ok`, `headSound_of_ok`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics Cardinal Set

universe u

namespace AsmTower

open Tower

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} #Λ < κ 0) (P : RealizerAlg.{u} Λ)

/-- The code of a small type, with the relation `R0`. -/
noncomputable def smallCode (R0 : Λ → Prop) {k : ℕ} {X : Type u} (h : #X < κ k) : U κ (k + 1) :=
  let a := Classical.choose (small_code (κ := κ k) X h)
  ((a, atag hm hi hΛ k (none, ⟨a, fun _ v => R0 v⟩)) : K κ k × K κ k)

/-- The code of a quotient at level `n + 1`: a class is realised by the realizers of its
representatives. -/
noncomputable def quotCodeA : ∀ (ℓ : ℕ) (A : U κ ℓ), (El κ A → El κ A → Prop) → U κ ℓ
  | 0, A, _ => A
  | n + 1, A, r =>
    let a := Classical.choose (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))
    let e : Iio a ≃ Quot r :=
      (Classical.choose_spec (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))).some
    ((a, atag hm hi hΛ n (none, ⟨a, fun x v => ∃ y, e x = Quot.mk r y ∧
      Rel hm hi hΛ (ℓ := n + 1) A y v⟩)) : K κ n × K κ n)

noncomputable def quotCodeAE : ∀ (ℓ : ℕ) (A : U κ ℓ) (r : El κ A → El κ A → Prop),
    El κ (quotCodeA hm hi hΛ ℓ A r) ≃ Quot r
  | 0, A, r => quotCodeE κ hm hi 0 A r
  | n + 1, A, r =>
    (Classical.choose_spec (small_code (κ := κ n) (Quot r) (quot_small κ hm hi A r))).some

/-- The code of a quotient at level `max 1 ℓ` (Metalean's `Defeq.quotDF`): at level `0` the
quotient of a proposition gets a code of level `1`, realised as at the higher levels. -/
noncomputable def quotCodeAM : ∀ (ℓ : ℕ) (A : U κ ℓ), (El κ A → El κ A → Prop) → U κ (max 1 ℓ)
  | 0, A, r =>
    let a := Classical.choose
      (small_code (κ := κ 0) (Quot r) (quot_small_le κ hm hi (m := 0) (by omega) A r))
    let e : Iio a ≃ Quot r := (Classical.choose_spec
      (small_code (κ := κ 0) (Quot r) (quot_small_le κ hm hi (m := 0) (by omega) A r))).some
    ((a, atag hm hi hΛ 0 (none, ⟨a, fun x v => ∃ y, e x = Quot.mk r y ∧
      Rel hm hi hΛ (ℓ := 0) A y v⟩)) : K κ 0 × K κ 0)
  | n + 1, A, r => quotCodeA hm hi hΛ (n + 1) A r

noncomputable def quotCodeAME : ∀ (ℓ : ℕ) (A : U κ ℓ) (r : El κ A → El κ A → Prop),
    El κ (quotCodeAM hm hi hΛ ℓ A r) ≃ Quot r
  | 0, A, r => (Classical.choose_spec
      (small_code (κ := κ 0) (Quot r) (quot_small_le κ hm hi (m := 0) (by omega) A r))).some
  | n + 1, A, r => quotCodeAE hm hi hΛ (n + 1) A r

/-- The code of a small type, with a relation that depends on the type. -/
noncomputable def smallCodeF (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) {k : ℕ}
    {X : Type u} (h : #X < κ k) : U κ (k + 1) :=
  let a := Classical.choose (small_code (κ := κ k) X h)
  let e : Iio a ≃ X := (Classical.choose_spec (small_code (κ := κ k) X h)).some
  ((a, atag hm hi hΛ k (none, ⟨a, fun x v => R h (e x) v⟩)) : K κ k × K κ k)

end AsmTower

open AsmTower Tower

variable {Λ : Type} {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} #Λ < κ 0) (P : RealizerAlg.{u} Λ)

/-- **The small types of the assembly tower**, with the relation `R0` on their codes. -/
noncomputable def asmSmall (R0 : Λ → Prop) : SmallModel (asmTower κ hm hi hΛ P) where
  Small k X := #X < κ k
  el h A := mk_El_lt hm hi h A
  ofInjective _ hf hY := (Cardinal.mk_le_of_injective hf).trans_lt hY
  sigma hX hY := sigma_lt κ hm hi hX hY
  punit k := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  fin k _ := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  iw hA hB x := iwBound (hi _) hA hB x
  code h := smallCode hm hi hΛ R0 h
  codeEquiv {k} {X} h := (Classical.choose_spec (small_code (κ := κ k) X h)).some

theorem rel_code (R0 : Λ → Prop) {k : ℕ} {X : Type u} (h : (asmSmall hm hi hΛ P R0).Small k X)
    (x : (asmTower κ hm hi hΛ P).El ((asmSmall hm hi hΛ P R0).code h)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmall hm hi hΛ P R0).code h) x v ↔ R0 v :=
  rel_mk hm hi hΛ _ _ _ x v

/-- **The small types of the assembly tower, with a relation per small type** `R h` on `X`. -/
noncomputable def asmSmallF (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) :
    SmallModel (asmTower κ hm hi hΛ P) where
  Small k X := #X < κ k
  el h A := mk_El_lt hm hi h A
  ofInjective _ hf hY := (Cardinal.mk_le_of_injective hf).trans_lt hY
  sigma hX hY := sigma_lt κ hm hi hX hY
  punit k := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  fin k _ := (lt_aleph0_of_finite _).trans_le (aleph0_le hm hi k)
  iw hA hB x := iwBound (hi _) hA hB x
  code h := smallCodeF hm hi hΛ R h
  codeEquiv {k} {X} h := (Classical.choose_spec (small_code (κ := κ k) X h)).some

theorem rel_codeF (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) {k : ℕ} {X : Type u}
    (h : (asmSmallF hm hi hΛ P R).Small k X)
    (x : (asmTower κ hm hi hΛ P).El ((asmSmallF hm hi hΛ P R).code h)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmSmallF hm hi hΛ P R).code h) x v ↔
      R h ((asmSmallF hm hi hΛ P R).codeEquiv h x) v :=
  rel_mk hm hi hΛ _ _ _ x v

/-- **Quotient codes of the assembly tower.** -/
noncomputable def asmQuot : QuotModel (asmTower κ hm hi hΛ P) where
  quot := fun {ℓ} A r => quotCodeA hm hi hΛ ℓ A r
  quotEquiv := fun {ℓ} A r => quotCodeAE hm hi hΛ ℓ A r
  quotM := fun {ℓ} A r => quotCodeAM hm hi hΛ ℓ A r
  quotEquivM := fun {ℓ} A r => quotCodeAME hm hi hΛ ℓ A r

/-- A class is realised by the realizers of its representatives. -/
theorem rel_quot {n : ℕ} (A : (asmTower κ hm hi hΛ P).U (n + 1))
    (r : (asmTower κ hm hi hΛ P).El A → (asmTower κ hm hi hΛ P).El A → Prop)
    (x : (asmTower κ hm hi hΛ P).El ((asmQuot hm hi hΛ P).quot A r)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmQuot hm hi hΛ P).quot A r) x v ↔
      ∃ y, (asmQuot hm hi hΛ P).quotEquiv A r x = Quot.mk r y ∧
        (asmTowerStruct hm hi hΛ P).Rel A y v :=
  rel_mk hm hi hΛ _ _ _ x v

/-- A class of a quotient at level `max 1 ℓ` (`QuotModel.quotM`, the code of upstream's `quotDF`)
is realised by the realizers of its representatives, at every level `ℓ` (Lean kernel lean4#14977,
lean4#16595: the quotient of a proposition is a type). -/
theorem rel_quotM {ℓ : ℕ} (A : (asmTower κ hm hi hΛ P).U ℓ)
    (r : (asmTower κ hm hi hΛ P).El A → (asmTower κ hm hi hΛ P).El A → Prop)
    (x : (asmTower κ hm hi hΛ P).El ((asmQuot hm hi hΛ P).quotM A r)) (v : Λ) :
    (asmTowerStruct hm hi hΛ P).Rel ((asmQuot hm hi hΛ P).quotM A r) x v ↔
      ∃ y, (asmQuot hm hi hΛ P).quotEquivM A r x = Quot.mk r y ∧
        (asmTowerStruct hm hi hΛ P).Rel A y v := by
  cases ℓ with
  | zero => exact rel_mk hm hi hΛ _ _ _ x v
  | succ n => exact rel_mk hm hi hΛ _ _ _ x v

/-- **The interpretation of inductive blocks in the assembly tower** (Metalean's block
interpretation over `asmSmall R0`, all rules proved). -/
theorem asmBlockRules (R0 : Λ → Prop) :
    BlockRules (asmSmall hm hi hΛ P R0) (recrVal (asmSmall hm hi hΛ P R0)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

noncomputable def asmInd (R0 : Λ → Prop) : IndInterp (asmTower κ hm hi hΛ P) :=
  blockInterp (asmSmall hm hi hΛ P R0) (recrVal _) (asmBlockRules hm hi hΛ P R0)

theorem asmInd_classical (R0 : Λ → Prop) : ClassicalInterp (asmInd hm hi hΛ P R0) :=
  blockInterp_classical _ _ (asmBlockRules hm hi hΛ P R0)

theorem asmBlockRulesF (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) :
    BlockRules (asmSmallF hm hi hΛ P R) (recrVal (asmSmallF hm hi hΛ P R)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

/-- Metalean's block interpretation over `asmSmallF R`. -/
noncomputable def asmIndF (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) :
    IndInterp (asmTower κ hm hi hΛ P) :=
  blockInterp (asmSmallF hm hi hΛ P R) (recrVal _) (asmBlockRulesF hm hi hΛ P R)

theorem asmIndF_classical (R : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → Λ → Prop) :
    ClassicalInterp (asmIndF hm hi hΛ P R) :=
  blockInterp_classical _ _ (asmBlockRulesF hm hi hΛ P R)

/-- **A model of every well-formed axiom-free environment** in the assembly tower. -/
theorem asm_models_of_extension (R0 : Λ → Prop) {ζ : Sigs} {E : Env ζ} (pre : E₀.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    ∃ H, Models (asmQuot hm hi hΛ P) (asmInd hm hi hΛ P R0) E H :=
  (Models.nil (Q := asmQuot hm hi hΛ P) (Ind := asmInd hm hi hΛ P R0)).extend pre hax hE

/-- **A model of `ClassicalEnv.E`** (`Quot.sound`, `propext`, `Classical.choice`). -/
theorem asm_models_classical (R0 : Λ → Prop) :
    ∃ H, Models (asmQuot hm hi hΛ P) (asmInd hm hi hΛ P R0) ClassicalEnv.E H :=
  classical_model (asmInd_classical hm hi hΛ P R0)

/-- **A model of every well-formed axiom-free extension of `ClassicalEnv.E`.** -/
theorem asm_models_of_classical_extension (R0 : Λ → Prop) {ζ : Sigs} {E : Env ζ}
    (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    (hE : EnvWF E) : ∃ H, Models (asmQuot hm hi hΛ P) (asmInd hm hi hΛ P R0) E H := by
  obtain ⟨_, hM⟩ := asm_models_classical hm hi hΛ P R0
  exact hM.extend pre hax hE

end NaturalModel.Struct3
