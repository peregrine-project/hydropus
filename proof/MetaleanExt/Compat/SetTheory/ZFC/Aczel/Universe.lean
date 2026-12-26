/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Aczel.Universe
public import Metalean.Level.Quot.Nat
public import Metalean.SetTheory.ZFC.Aczel
public import MetaleanExt.Compat.SetTheory.ZFC.Aczel
public import MetaleanExt.Compat.SetTheory.ZFC.VonNeumann
public import Metalean.SetTheory.ZFC.Universe.Sort

public section

namespace ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

theorem Aczel.piMap_mem_vonNeumann {κ : Cardinal} (hκ : κ.IsInaccessible)
    {a b : ZFSet} (ha : a ∈ V_ κ.ord) (hb : ∀ x ∈ a, ZFSet.app b x ∈ V_ κ.ord) :
    Aczel.piMap a b ∈ V_ κ.ord := by
  apply image_mem_vonNeumann hκ (pi_mem_vonNeumann hκ ha hb)
  intro f hf
  exact Aczel.lam_mem_vonNeumann hκ ha fun x hx =>
    isTransitive_vonNeumann _ _ (hb x hx) (app_mem_of_mem_pi hf hx)

theorem Aczel.mem_vonNeumann_of_mem_piMap {κ : Cardinal} (hκ : κ.IsInaccessible)
    {a b f : ZFSet} (ha : a ∈ V_ κ.ord) (hf : f ∈ Aczel.piMap a b)
    (hb : ∀ x ∈ a, Aczel.app f x ∈ V_ κ.ord) : f ∈ V_ κ.ord := by
  obtain ⟨g, hg, rfl⟩ := Aczel.mem_piMap.mp hf
  apply Aczel.lam_mem_vonNeumann hκ ha
  intro x hx
  simpa [Aczel.app_lam hx] using hb x hx

theorem lam_mem_type {n : Nat} {a : ZFSet} {f : ZFSet → ZFSet} (ha : a ∈ U_ n)
    (hf : ∀ x ∈ a, f x ∈ U_ n) : Aczel.lam a f ∈ U_ n :=
  Aczel.lam_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) ha hf

theorem piMap_mem_type {n : Nat} {a b : ZFSet} (ha : a ∈ U_ n)
    (hb : ∀ x ∈ a, app b x ∈ U_ n) : Aczel.piMap a b ∈ U_ n :=
  Aczel.piMap_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) ha hb

theorem type_mem_of_mem_piMap {n : Nat} {a b f : ZFSet} (ha : a ∈ U_ n)
    (hf : f ∈ Aczel.piMap a b) (hb : ∀ x ∈ a, Aczel.app f x ∈ U_ n) : f ∈ U_ n :=
  Aczel.mem_vonNeumann_of_mem_piMap (Cardinal.inaccessible_isInaccessible n) ha hf hb

/-- `type_mem_of_mem_piMap` for upstream's `Aczel.pi`. -/
theorem type_mem_of_mem_pi {n : Nat} {a f : ZFSet} {b : ZFSet → ZFSet} (ha : a ∈ U_ n)
    (hf : f ∈ Aczel.pi a b) (hb : ∀ x ∈ a, Aczel.app f x ∈ U_ n) : f ∈ U_ n := by
  obtain ⟨g, -, rfl⟩ := Aczel.mem_pi.mp hf
  exact lam_mem_type ha fun x hx => by simpa [Aczel.app_lam hx] using hb x hx

end ZFSet
