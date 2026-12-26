import NaturalModel.HRelStruct.Inst
import MetaleanExt.StructSemantics.Existence

/-!
# A witness for the laws `HLawsS` and for `HHeadSound`

* `towerM`: Metalean's structural model of its own tower of inaccessibles
  (`towerModel Cardinal.inaccessible …`, `Existence.lean`); a code of level `n + 1` decodes to an
  initial segment of `(κ n).ord.ToType`.
* `towerCode`: its objects coded by von Neumann ordinals (`Ordinal.typein`, `Ordinal.toZFSet`);
  injective on the members of each type (`towerCode_inj`), and the codes of the members of a code
  of level `l` form an element of `S_ l` (`towerCode_small`: their ranks are below `κ n`, and
  `S_ (n + 1) = V_ (κ n).ord`).
* `towerPair := parS sTower towerM towerM towerCode towerCode …` satisfies `HLawsS` (`towerPair_laws`).
* `hheadSound_nil`: the relational head rules hold in the empty signature; with
  `towerPair_laws` this instantiates `hrelSoundnessS` (`hrelSoundness_tower_nil`).
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet Cardinal

universe u

/-- Metalean's structural model of its own tower of inaccessibles. -/
noncomputable abbrev towerM : StructModel.{u} :=
  towerModel Cardinal.inaccessible.{u} inaccessible_strictMono inaccessible_isInaccessible

/-- The coding of the objects of `towerM` by von Neumann ordinals. -/
noncomputable def towerCode : towerM.{u}.Obj → ZFSet.{u}
  | none => ∅
  | some ⟨0, _, _⟩ => ∅
  | some ⟨n + 1, _, x⟩ =>
    (Ordinal.typein (α := (Cardinal.inaccessible.{u} n).ord.ToType) (· < ·) x.1).toZFSet

theorem toZFSet_injective : Function.Injective (Ordinal.toZFSet : Ordinal.{u} → ZFSet.{u}) :=
  fun a b h => by simpa only [Ordinal.rank_toZFSet] using congrArg ZFSet.rank h

theorem towerCode_inj : ∀ (A : towerM.{u}.Ty) (x y : towerM.Elt A),
    towerCode (towerM.enc A x) = towerCode (towerM.enc A y) → x = y := by
  rintro ⟨ℓ, c⟩ x y h
  cases ℓ with
  | zero => exact (towerM.prop_subsingleton c).elim x y
  | succ n =>
    rw [towerM.enc_ne_zero (Nat.succ_ne_zero n), towerM.enc_ne_zero (Nat.succ_ne_zero n)] at h
    dsimp only [towerCode] at h
    exact Subtype.ext (Ordinal.typein_injective _ (toZFSet_injective h))

theorem towerCode_small : SmallS sTower towerM.{u} towerCode := by
  rintro (_ | n) c
  · show _ ∈ S_ 0
    rw [sort_zero_eq]
    refine ZFSet.mem_powerset.2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := mem_codesOf.1 hz
    rw [towerM.enc_zero rfl]
    exact ZFSet.mem_singleton.2 rfl
  · show _ ∈ V_ (Cardinal.inaccessible.{u} n).ord
    rw [ZFSet.mem_vonNeumann]
    refine lt_of_le_of_lt
      (b := Ordinal.typein (α := (Cardinal.inaccessible.{u} n).ord.ToType) (· < ·) c.1) ?_
      (Ordinal.typein_lt_self _)
    refine (ZFSet.rank_le_iff).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := mem_codesOf.1 hz
    rw [towerM.enc_ne_zero (Nat.succ_ne_zero n)]
    show (Ordinal.toZFSet
      (Ordinal.typein (α := (Cardinal.inaccessible.{u} n).ord.ToType) (· < ·) x.1)).rank < _
    rw [Ordinal.rank_toZFSet]
    exact (Ordinal.typein_lt_typein _).2 x.2

/-- **The witness pair**: `towerM` related to itself by all relations with witness sets in
`S_ l`. -/
noncomputable def towerPair : HModelS.{u} :=
  parS sTower towerM towerM towerCode towerCode towerCode_inj towerCode_inj

/-- **The laws hold** for the witness pair. -/
theorem towerPair_laws : HLawsS towerPair.{u} :=
  parS_laws towerCode_small towerCode_small

/-- In the empty signature the relational head rules hold vacuously. -/
theorem hheadSound_nil {ℓ : Nat} (M : HModelS.{u}) (H₁ : HeadSem .nil M.M₁)
    (H₂ : HeadSem .nil M.M₂) (HR : HeadSemH .nil M) (ν : Param ℓ → Nat) :
    HHeadSound E₀ M H₁ H₂ HR ν where
  const := fun {_ _ _ _ η} => nomatch η
  ind := fun {_ _ _ η} => nomatch η
  ctor := fun {_ _ _ η} => nomatch η
  recr := fun {_ _ _ η} => nomatch η
  etaStruct := fun {_ _ _ η} => nomatch η
  iota := fun {_ _ _ η} => nomatch η
  quot := fun {_ _ η} => nomatch η
  quotMk := fun {_ _ η} => nomatch η
  quotLift := fun {_ _ η} => nomatch η
  quotInd := fun {_ _ η} => nomatch η
  quotIota := fun {_ _ η} => nomatch η
  delta := fun {_ _ _ η} => nomatch η

/-- The relational head semantics of the empty signature. -/
def HeadSemH.trivial (M : HModelS.{u}) : HeadSemH .nil M where
  const _ _ := ∅
  ind _ _ _ _ _ := ∅
  ctor _ _ _ _ _ _ _ := ∅
  recr _ _ _ _ _ _ _ _ _ := ∅
  quot _ _ _ _ := ∅
  quotMk _ _ _ _ _ := ∅
  quotLift _ _ _ _ _ _ _ _ _ := ∅
  quotInd _ _ _ _ _ _ _ := ∅

/-- **Non-vacuity**: `hrelSoundnessS` with every hypothesis discharged, for the witness pair in
the empty environment. -/
theorem hrelSoundness_tower_nil {ℓ : Nat} (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx .nil ℓ 0 n}
    {e₁ e₂ t : Expr .nil ℓ n} (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E₀[Γ] ⊢ ok)
    (γ₁ γ₂ : Fin n → towerPair.{u}.M₁.Obj) (ρ : Fin n → ZFSet.{u})
    (hγ₁ : CtxVal E₀ towerPair.M₁ (HeadSem.trivial .nil _) ν Γ γ₁)
    (hγ₂ : CtxVal E₀ towerPair.M₂ (HeadSem.trivial .nil _) ν Γ γ₂)
    (hρ : HRelCtx E₀ towerPair (HeadSem.trivial .nil _) (HeadSem.trivial .nil _)
      (HeadSemH.trivial _) ν Γ γ₁ γ₂ ρ) :
    denH E₀ towerPair (HeadSem.trivial .nil _) (HeadSem.trivial .nil _) (HeadSemH.trivial _) ν Γ
        e₁ γ₁ γ₂ ρ =
      denH E₀ towerPair (HeadSem.trivial .nil _) (HeadSem.trivial .nil _) (HeadSemH.trivial _) ν
        Γ e₂ γ₁ γ₂ ρ ∧
    denH E₀ towerPair (HeadSem.trivial .nil _) (HeadSem.trivial .nil _) (HeadSemH.trivial _) ν Γ
        e₁ γ₁ γ₂ ρ ∈
      towerPair.witAt (denH E₀ towerPair (HeadSem.trivial .nil _) (HeadSem.trivial .nil _)
          (HeadSemH.trivial _) ν Γ t γ₁ γ₂ ρ)
        (den E₀ towerPair.M₁ (HeadSem.trivial .nil _) ν Γ e₁ γ₁)
        (den E₀ towerPair.M₂ (HeadSem.trivial .nil _) ν Γ e₁ γ₂) :=
  hrelSoundnessS towerPair_laws envWF_nil (headSound_nil _ _ ν) (headSound_nil _ _ ν)
    (hheadSound_nil _ _ _ _ ν) h hΓ γ₁ γ₂ ρ hγ₁ hγ₂ hρ

end NaturalModel.HRelStruct
