import PolyFun.PFunctor.NaturalModel
import MetaleanExt.StructSemantics.Core

/-!
# Displays over the common core of the models

`Metalean.StructSemantics.ModelCore` has the seven fields that Metalean's `StructModel` and
`NaturalModel.LeanModel` share (`U`, `El`, `univ`, `univEquiv`, `pi` into `Nat.imax`, `piEquiv`,
`prop_subsingleton`); both structures extend it.

`ModelCore.Disp M` is a display over a core `M`: displayed types over codes, displayed elements over
elements, the displayed universe and displayed `Π` with application. `LeanModel.Disp`
(`NaturalModel/Disp.lean`) extends it with the remaining type formers.
-/

namespace Metalean.StructSemantics

universe w w₁ w₂ w₃ v

namespace ModelCore

variable (M : ModelCore.{w})

/-! ## Universe polynomials and the `Π`-structure at a fixed level -/

/-- The universe polynomial of level `ℓ`. -/
abbrev poly (ℓ : Nat) : PFunctor.{w, w} := PFunctor.NaturalModel.univPoly (M.El (ℓ := ℓ))

/-- Transport of a code along an equality of levels. -/
def castU {ℓ ℓ' : Nat} (h : ℓ = ℓ') (A : M.U ℓ) : M.U ℓ' := h ▸ A

/-- Transport along an equality of levels does not change the decoding. -/
def elCast {ℓ ℓ' : Nat} (h : ℓ = ℓ') (A : M.U ℓ) : M.El (M.castU h A) ≃ M.El A := by
  subst h
  exact Equiv.refl _

theorem imax_self (ℓ : Nat) : Nat.imax ℓ ℓ = ℓ := by
  unfold Nat.imax
  split
  · omega
  · exact Nat.max_self ℓ

/-- At every level the `Π`-structure is PolyFun's `PiCodes`. -/
def piCodes (ℓ : Nat) : PFunctor.NaturalModel.PiCodes (M.El (ℓ := ℓ)) where
  pi A B := M.castU (imax_self ℓ) (M.pi A B)
  piEquiv A B := (M.elCast _ _).trans (M.piEquiv A B)

/-- The cartesian lens `piPoly El → univPoly El` of the `Π`-structure at level `ℓ`. -/
def piStructure (ℓ : Nat) : PFunctor.NaturalModel.PiStructure (M.El (ℓ := ℓ)) :=
  PFunctor.NaturalModel.piCodesEquiv _ (M.piCodes ℓ)

/-- `Π` into `Prop`, landing in `Prop` (impredicativity). -/
def piProp {ℓ : Nat} (A : M.U ℓ) (B : M.El A → M.U 0) : M.U 0 := M.pi A B

/-! ## Displays over the core -/

/-- **A displayed structure over a `ModelCore`**: displayed types over codes, displayed elements
over elements, the displayed universe and displayed `Π` with application. -/
structure Disp : Type (max w (v + 1)) where
  /-- Displayed types over a code. -/
  Ty : {ℓ : Nat} → M.U ℓ → Type v
  /-- Displayed elements over an element. -/
  Tm : {ℓ : Nat} → {A : M.U ℓ} → Ty A → M.El A → Type v
  /-- The displayed universe. -/
  univD : (ℓ : Nat) → Ty (M.univ ℓ)
  /-- A displayed element of the universe is a displayed type. -/
  univDEquiv : ∀ (ℓ : Nat) (a : M.El (M.univ ℓ)), Tm (univD ℓ) a ≃ Ty (M.univEquiv ℓ a)
  /-- Displayed `Π`. -/
  piD : {ℓ ℓ' : Nat} → {A : M.U ℓ} → {B : M.El A → M.U ℓ'} → (AD : Ty A) →
    ((x : M.El A) → Tm AD x → Ty (B x)) → Ty (M.pi A B)
  /-- Displayed application. -/
  appD : ∀ {ℓ ℓ' : Nat} {A : M.U ℓ} {B : M.El A → M.U ℓ'} (AD : Ty A)
    (BD : (x : M.El A) → Tm AD x → Ty (B x)) {f : M.El (M.pi A B)} {x : M.El A},
    Tm (piD AD BD) f → (xd : Tm AD x) → Tm (BD x xd) (M.piEquiv A B f x)

/-- The trivial display over the core: every displayed type and element is `PUnit`. -/
def trivialDisp : Disp.{w, v} M where
  Ty _ := PUnit
  Tm _ _ := PUnit
  univD _ := PUnit.unit
  univDEquiv _ _ := Equiv.refl _
  piD _ _ := PUnit.unit
  appD := by intros; exact PUnit.unit

variable (N : ModelCore.{w₂})

/-- **A two-sided displayed structure over a pair of `ModelCore`s**: displayed types over pairs
of codes, displayed elements over pairs of elements, the displayed universe and displayed `Π`
with application, over codes built componentwise. -/
structure Disp₂ : Type (max w w₂ (v + 1)) where
  /-- Displayed types over a pair of codes. -/
  Ty : {ℓ₁ ℓ₂ : Nat} → M.U ℓ₁ → N.U ℓ₂ → Type v
  /-- Displayed elements over a pair of elements. -/
  Tm : {ℓ₁ ℓ₂ : Nat} → {A₁ : M.U ℓ₁} → {A₂ : N.U ℓ₂} → Ty A₁ A₂ → M.El A₁ → N.El A₂ → Type v
  /-- The displayed universe. -/
  univD : (ℓ : Nat) → Ty (M.univ ℓ) (N.univ ℓ)
  /-- A displayed element of the universe is a displayed type. -/
  univDEquiv : ∀ (ℓ : Nat) (a₁ : M.El (M.univ ℓ)) (a₂ : N.El (N.univ ℓ)),
    Tm (univD ℓ) a₁ a₂ ≃ Ty (M.univEquiv ℓ a₁) (N.univEquiv ℓ a₂)
  /-- Displayed `Π`. -/
  piD : {ℓ ℓ' : Nat} → {A₁ : M.U ℓ} → {A₂ : N.U ℓ} → {B₁ : M.El A₁ → M.U ℓ'} →
    {B₂ : N.El A₂ → N.U ℓ'} → (AD : Ty A₁ A₂) →
    ((x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂)) →
    Ty (M.pi A₁ B₁) (N.pi A₂ B₂)
  /-- Displayed application. -/
  appD : ∀ {ℓ ℓ' : Nat} {A₁ : M.U ℓ} {A₂ : N.U ℓ} {B₁ : M.El A₁ → M.U ℓ'}
    {B₂ : N.El A₂ → N.U ℓ'} (AD : Ty A₁ A₂)
    (BD : (x₁ : M.El A₁) → (x₂ : N.El A₂) → Tm AD x₁ x₂ → Ty (B₁ x₁) (B₂ x₂))
    {f₁ : M.El (M.pi A₁ B₁)} {f₂ : N.El (N.pi A₂ B₂)} {x₁ : M.El A₁} {x₂ : N.El A₂},
    Tm (piD AD BD) f₁ f₂ → (xd : Tm AD x₁ x₂) →
      Tm (BD x₁ x₂ xd) (M.piEquiv A₁ B₁ f₁ x₁) (N.piEquiv A₂ B₂ f₂ x₂)

/-! ## Morphisms -/

/-- A morphism of `ModelCore`s: a levelwise map of codes with an equivalence of decodings, which
preserves the `Π`-codes. Preservation of the universe codes is the predicate
`Hom.PreservesUniv`; the forgetful map from the assembly model to the set model preserves `Π` but
not the universe codes. -/
structure Hom (M : ModelCore.{w₁}) (N : ModelCore.{w₂}) where
  /-- The map of codes. -/
  mapU : {ℓ : Nat} → M.U ℓ → N.U ℓ
  /-- The decoding of a code is equivalent to the decoding of its image. -/
  mapEl : {ℓ : Nat} → (A : M.U ℓ) → M.El A ≃ N.El (mapU A)
  map_pi : ∀ {ℓ ℓ' : Nat} (A : M.U ℓ) (B : M.El A → M.U ℓ'),
    mapU (M.pi A B) = N.pi (mapU A) fun y => mapU (B ((mapEl A).symm y))

/-- The identity morphism. -/
def Hom.id (M : ModelCore.{w₁}) : Hom M M where
  mapU A := A
  mapEl _ := Equiv.refl _
  map_pi _ _ := rfl

/-- Composition of morphisms. -/
def Hom.comp {M : ModelCore.{w₁}} {N : ModelCore.{w₂}} {K : ModelCore.{w₃}} (g : Hom N K)
    (f : Hom M N) : Hom M K where
  mapU A := g.mapU (f.mapU A)
  mapEl A := (f.mapEl A).trans (g.mapEl (f.mapU A))
  map_pi A B := by rw [f.map_pi, g.map_pi]; rfl

variable {M N}

/-- A morphism preserves the universe codes. -/
def Hom.PreservesUniv (h : Hom M N) : Prop := ∀ ℓ, h.mapU (M.univ ℓ) = N.univ ℓ

theorem Hom.preservesUniv_id : (Hom.id M).PreservesUniv := fun _ => rfl

theorem Hom.PreservesUniv.comp {K : ModelCore.{w₃}} {g : Hom N K} {f : Hom M N}
    (hg : g.PreservesUniv) (hf : f.PreservesUniv) : (g.comp f).PreservesUniv := fun ℓ => by
  change g.mapU (f.mapU (M.univ ℓ)) = K.univ ℓ
  rw [hf ℓ, hg ℓ]

/-- A morphism commutes with transport along an equality of levels. -/
theorem Hom.mapU_castU (h : Hom M N) {ℓ ℓ' : Nat} (e : ℓ = ℓ') (A : M.U ℓ) :
    h.mapU (M.castU e A) = N.castU e (h.mapU A) := by
  subst e
  rfl

end ModelCore

end Metalean.StructSemantics

namespace NaturalModel

open Metalean.StructSemantics (ModelCore)
open PFunctor.NaturalModel (univPoly PiStructure)

universe w w₁ w₂ w₃

/-! ## Levelled natural models -/

/-- **A levelled natural model on `Type`** in PolyFun's sense: at each level a universe
polynomial `univPoly El` with a `Π`-structure, a cartesian lens `piPoly El → univPoly El`. -/
structure LevelModel : Type (w + 1) where
  /-- Codes of level `ℓ`. -/
  U : Nat → Type w
  /-- Decoding of codes. -/
  El : {ℓ : Nat} → U ℓ → Type w
  /-- The `Π`-structure at each level. -/
  pi : (ℓ : Nat) → PiStructure (El (ℓ := ℓ))

namespace LevelModel

/-- The identity cartesian lens. -/
def cartId (P : PFunctor.{w, w}) : PFunctor.CartLens P P := ⟨fun a => a, fun _ => Equiv.refl _⟩

/-- Composition of cartesian lenses. -/
def cartComp {P Q R : PFunctor.{w, w}} (g : PFunctor.CartLens Q R) (f : PFunctor.CartLens P Q) :
    PFunctor.CartLens P R :=
  ⟨fun a => g.toFunA (f.toFunA a), fun a => (f.fibEquiv a).trans (g.fibEquiv (f.toFunA a))⟩

/-- A morphism of levelled natural models: at each level a cartesian lens of universe
polynomials that commutes with the `Π`-structures on positions. -/
structure Hom (M N : LevelModel.{w}) where
  /-- The cartesian lens at each level. -/
  map : (ℓ : Nat) → PFunctor.CartLens (univPoly (M.El (ℓ := ℓ))) (univPoly (N.El (ℓ := ℓ)))
  map_pi : ∀ (ℓ : Nat) (A : M.U ℓ) (B : M.El A → M.U ℓ),
    (map ℓ).toFunA ((M.pi ℓ).toFunA ⟨A, B⟩) =
      (N.pi ℓ).toFunA ⟨(map ℓ).toFunA A, fun y => (map ℓ).toFunA (B (((map ℓ).fibEquiv A).symm y))⟩

/-- The identity morphism. -/
def Hom.id (M : LevelModel.{w}) : Hom M M where
  map _ := cartId _
  map_pi _ _ _ := rfl

/-- Composition of morphisms. -/
def Hom.comp {M N K : LevelModel.{w}} (g : Hom N K) (f : Hom M N) : Hom M K where
  map ℓ := cartComp (g.map ℓ) (f.map ℓ)
  map_pi ℓ A B :=
    (congrArg (g.map ℓ).toFunA (f.map_pi ℓ A B)).trans (g.map_pi ℓ _ _)

end LevelModel

/-! ## The functor from `ModelCore` -/

/-- **The levelled natural model of a `ModelCore`**: at level `ℓ` the universe polynomial
`univPoly El` with the `Π`-structure `piCodesEquiv (piCodes ℓ)`. -/
def _root_.Metalean.StructSemantics.ModelCore.toNaturalModel (M : ModelCore.{w}) :
    LevelModel.{w} where
  U := M.U
  El := M.El
  pi := M.piStructure

/-- The action of `toNaturalModel` on morphisms: at each level the cartesian lens of the map of
codes, with the equivalences of decodings as fibres. -/
def _root_.Metalean.StructSemantics.ModelCore.Hom.toNaturalModel {M N : ModelCore.{w}}
    (h : ModelCore.Hom M N) : LevelModel.Hom M.toNaturalModel N.toNaturalModel where
  map _ := ⟨h.mapU, h.mapEl⟩
  map_pi _ A B :=
    (h.mapU_castU _ (M.pi A B)).trans (congrArg (N.castU _) (h.map_pi A B))

/-- `toNaturalModel` preserves identities. -/
theorem toNaturalModel_map_id (M : ModelCore.{w}) :
    (ModelCore.Hom.id M).toNaturalModel = LevelModel.Hom.id M.toNaturalModel :=
  rfl

/-- `toNaturalModel` preserves composition. -/
theorem toNaturalModel_map_comp {M N K : ModelCore.{w}} (g : ModelCore.Hom N K)
    (f : ModelCore.Hom M N) :
    (g.comp f).toNaturalModel = g.toNaturalModel.comp f.toNaturalModel :=
  rfl

/-- The `Π`-structure of the natural model at level `ℓ` is `piCodesEquiv` of the `Π`-codes. -/
theorem toNaturalModel_pi (M : ModelCore.{w}) (ℓ : Nat) :
    M.toNaturalModel.pi ℓ = PFunctor.NaturalModel.piCodesEquiv _ (M.piCodes ℓ) :=
  rfl

/-- The `Π`-codes of a `ModelCore` at level `ℓ` are recovered from its natural model. -/
theorem piCodes_eq_toNaturalModel (M : ModelCore.{w}) (ℓ : Nat) :
    M.piCodes ℓ = (PFunctor.NaturalModel.piCodesEquiv _).symm (M.toNaturalModel.pi ℓ) :=
  ((PFunctor.NaturalModel.piCodesEquiv _).symm_apply_apply _).symm

end NaturalModel
