/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Universe.Type
public import Metalean.SetTheory.ZFC.VonNeumann
public import MetaleanExt.Compat.SetTheory.ZFC.VonNeumann
public import Metalean.SetTheory.Cardinal.Inaccessible
public import Metalean.SetTheory.ZFC.Function
public import MetaleanExt.Compat.SetTheory.ZFC.Function
import MetaleanExt.Compat.Grind

public section

universe u

namespace ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable


variable {n m : Nat} {a b x y : ZFSet.{u}}

theorem omega_mem_type : omega ∈ U_ n :=
  omega_mem_vonNeumann (by
    simpa using Cardinal.ord_lt_ord.mpr (Cardinal.inaccessible_isInaccessible n).aleph0_lt)

@[zfBounds ←] theorem pairing_mem_type (hx : x ∈ U_ n) (hy : y ∈ U_ n) : {x, y} ∈ U_ n :=
  pairing_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit hx hy

@[zfBounds ←] theorem union_mem_type (hx : x ∈ U_ n) (hy : y ∈ U_ n) : x ∪ y ∈ U_ n :=
  union_mem_vonNeumann hx hy

@[zfBounds ←] theorem sep_mem_type {p : ZFSet → Prop} (hx : x ∈ U_ n) : x.sep p ∈ U_ n :=
  mem_type_of_subset hx sep_subset

@[zfBounds ←] theorem image_mem_type {f : ZFSet → ZFSet}
    (hx : x ∈ U_ n) (hf : ∀ y ∈ x, f y ∈ U_ n) : image f x ∈ U_ n :=
  image_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) hx hf

theorem prod_mem_type (hx : x ∈ U_ n) (hy : y ∈ U_ n) : prod x y ∈ U_ n :=
  prod_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit hx hy

theorem fst_mem_type {p : ZFSet} (hp : p ∈ U_ n) : fst p ∈ U_ n :=
  fst_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit.bot_lt hp

theorem snd_mem_type {p : ZFSet} (hp : p ∈ U_ n) : snd p ∈ U_ n :=
  snd_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit.bot_lt hp

theorem pi_mem_type (ha : a ∈ U_ n)
    (hb : ∀ x ∈ a, app b x ∈ U_ n) : pi a b ∈ U_ n :=
  pi_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) ha hb

@[zfBounds ←] theorem sigma_mem_type (ha : a ∈ U_ n)
    (hb : ∀ x ∈ a, app b x ∈ U_ n) : σ a b ∈ U_ n :=
  sigma_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) ha hb

end ZFSet

