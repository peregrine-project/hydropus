/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.SmallSupport
public import Metalean.SetTheory.ZFC.VonNeumann
public import MetaleanExt.Compat.SetTheory.ZFC.VonNeumann
public import Metalean.SetTheory.Cardinal.Inaccessible

public section

universe u

namespace ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

@[expose] def SmallOver (Λ X : ZFSet) : Prop :=
  ∃ i ∈ Λ, ∃ g : ZFSet → ZFSet, X ⊆ image g i

theorem exists_closed_of_smallSupport {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {Φ : ZFSet.{u} → ZFSet.{u}} (hmono : Monotone Φ)
    (hΦ : ∀ X, X ∈ V_ κ.ord → Φ X ∈ V_ κ.ord)
    {Λ : ZFSet.{u}} (hΛ : Λ ∈ V_ κ.ord)
    (hsupp : ∀ X z, z ∈ Φ X → ∃ X₀, X₀ ⊆ X ∧ SmallOver Λ X₀ ∧ z ∈ Φ X₀) :
    ∃ W, W ∈ V_ κ.ord ∧ Φ W ⊆ W := by
  refine exists_closed_of_indexed_support hκ hmono hΦ
    (ι := ⋃₀ Λ) (card_lt_of_mem_vonNeumann hκ (sUnion_mem_vonNeumann hΛ)) ?_
  intro X z hz
  obtain ⟨X₀, hX₀, ⟨i, hi, g, hg⟩, hz⟩ := hsupp X z hz
  refine ⟨X₀, hX₀, ⟨fun j => g j.1, ?_⟩, hz⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp (hg hx)
  exact mem_range.mpr ⟨⟨j, mem_sUnion.mpr ⟨i, hi, hj⟩⟩, rfl⟩

end ZFSet

