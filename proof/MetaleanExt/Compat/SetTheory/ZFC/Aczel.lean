/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Aczel
public import Metalean.SetTheory.ZFC.Function
public import MetaleanExt.Compat.SetTheory.ZFC.Function
public import Metalean.SetTheory.ZFC.Truth
public import MetaleanExt.Compat.SetTheory.ZFC.Truth

@[expose] public noncomputable section

universe u

namespace ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

namespace Aczel

def piMap (a b : ZFSet) : ZFSet := image (fun f => lam a (ZFSet.app f)) (ZFSet.pi a b)

theorem mem_piMap {a b z : ZFSet} :
    z ∈ piMap a b ↔ ∃ f ∈ ZFSet.pi a b, z = lam a (ZFSet.app f) :=
  mem_image'

theorem lam_mem_piMap {a b : ZFSet} {fn : ZFSet → ZFSet}
    (hb : ∀ x ∈ a, fn x ∈ ZFSet.app b x) : lam a fn ∈ piMap a b :=
  mem_piMap.mpr ⟨map fn a, map_mem_pi hb,
    lam_congr fun _ hx => (app_map hx).symm⟩

/-- The earlier `Π`-set of a function set `b` is upstream's `Π`-set of the family `ZFSet.app b`. -/
theorem piMap_eq_pi {a b : ZFSet} : piMap a b = pi a (ZFSet.app b) := by
  ext z
  rw [mem_piMap, Aczel.mem_pi]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨ZFSet.app f, fun x hx => (ZFSet.mem_pi.mp hf).app_mem hx, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨map g a, map_mem_pi hg, lam_congr fun _ hx => (app_map hx).symm⟩

theorem piMap_mono_cod {a b b' : ZFSet} (hb : ∀ x ∈ a, ZFSet.app b x ⊆ ZFSet.app b' x) :
    piMap a b ⊆ piMap a b' := fun f hf => by
  rw [piMap_eq_pi] at hf ⊢
  rw [← Aczel.lam_app hf]
  exact Aczel.lam_mem_pi fun x hx => hb x hx (Aczel.app_mem hf hx)

theorem piMap_inter {a b b' c fn : ZFSet} (hf : fn ∈ piMap a b) (hf' : fn ∈ piMap a b')
    (h : ∀ x ∈ a, ∀ z, z ∈ ZFSet.app b x → z ∈ ZFSet.app b' x → z ∈ ZFSet.app c x) : fn ∈ piMap a c := by
  rw [piMap_eq_pi] at hf hf' ⊢
  rw [← Aczel.lam_app hf]
  exact Aczel.lam_mem_pi fun x hx => h x hx _ (Aczel.app_mem hf hx) (Aczel.app_mem hf' hx)

/-- `piMap_mono_cod` for upstream's `Aczel.pi`. -/
theorem pi_mono_cod {a : ZFSet} {b b' : ZFSet → ZFSet} (hb : ∀ x ∈ a, b x ⊆ b' x) :
    pi a b ⊆ pi a b' := fun f hf => by
  rw [← Aczel.lam_app hf]
  exact Aczel.lam_mem_pi fun x hx => hb x hx (Aczel.app_mem hf hx)

/-- `piMap_inter` for upstream's `Aczel.pi`. -/
theorem pi_inter {a fn : ZFSet} {b b' c : ZFSet → ZFSet} (hf : fn ∈ pi a b) (hf' : fn ∈ pi a b')
    (h : ∀ x ∈ a, ∀ z, z ∈ b x → z ∈ b' x → z ∈ c x) : fn ∈ pi a c := by
  rw [← Aczel.lam_app hf]
  exact Aczel.lam_mem_pi fun x hx => h x hx _ (Aczel.app_mem hf hx) (Aczel.app_mem hf' hx)

theorem piMap_mem_truth {a b : ZFSet} (hb : ∀ x ∈ a, ZFSet.app b x ∈ truth) :
    piMap a b ∈ truth := by
  rw [mem_powerset]
  intro w hw
  obtain ⟨f, hf, rfl⟩ := mem_piMap.mp hw
  refine mem_verum.mpr (lam_eq_empty fun x hx => ?_)
  have hmem := app_mem_of_mem_pi hf hx
  rcases mem_truth.mp (hb x hx) with he | he
  · simp [he] at hmem
  · rw [he] at hmem
    exact mem_verum.mp hmem

def indexedLam {ι : Type*} [Small.{u} ι] (key value : ι → ZFSet.{u}) : ZFSet.{u} :=
  ⋃ i, image (pair (key i)) (value i)

theorem app_indexedLam {ι : Type*} [Small.{u} ι] {key value : ι → ZFSet.{u}}
    (hkey : Function.Injective key) (i : ι) :
    app (indexedLam key value) (key i) = value i := by
  ext z
  rw [mem_app]
  constructor
  · rintro ⟨p, hp, hfst, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    rw [fst_pair] at hfst
    cases hkey hfst
    simpa using hv
  · intro hz
    exact ⟨pair (key i) z, mem_iUnion.mpr ⟨i, mem_image.mpr ⟨z, hz, rfl⟩⟩,
      by simp, by simp⟩

theorem app_indexedLam_eq_empty {ι : Type*} [Small.{u} ι]
    {key value : ι → ZFSet.{u}} {x : ZFSet.{u}} (hx : ∀ i, key i ≠ x) :
    app (indexedLam key value) x = ∅ := by
  apply (eq_empty _).mpr
  intro z hz
  have ⟨p, hp, hfst, _⟩ := mem_app.mp hz
  have ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
  exact hx i (by simpa using hfst)

end Aczel

def branch (c a b : ZFSet) : ZFSet := fibreOp (image (pair falsum) a ∪ image (pair verum) b) c

@[simp] theorem branch_falsum (a b : ZFSet) : branch falsum a b = a := by
  ext
  simp [branch, eq_comm]

@[simp] theorem branch_verum (a b : ZFSet) : branch verum a b = b := by
  ext
  simp [branch]

theorem squash_eq_verum {s x : ZFSet} (hx : x ∈ s) : squash s = verum := by
  ext
  rw [mem_squash, mem_verum]
  exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨x, hx, hz⟩⟩

@[simp] theorem squash_falsum : squash falsum = falsum :=
  (eq_empty _).2 fun _ hz =>
    have ⟨_, hw, _⟩ := mem_squash.mp hz
    notMem_empty _ hw

end ZFSet

