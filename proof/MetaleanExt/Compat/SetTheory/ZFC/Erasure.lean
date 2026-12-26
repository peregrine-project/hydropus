/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Aczel
public import MetaleanExt.Compat.SetTheory.ZFC.Aczel
public import Metalean.SetTheory.ZFC.Universe.Sort

public section

namespace Metalean

open ZFSet

@[simp] theorem propSet_zero (carrier : ZFSet) : propSet 0 carrier = squash carrier :=
  ite_eq_left rfl

noncomputable def propGet (level : Nat) (carrier value : ZFSet) : ZFSet :=
  if level = 0 then Classical.epsilon (· ∈ carrier) else value

theorem propGet_of_ne_zero {level : Nat} (h : level ≠ 0)
    (carrier value : ZFSet) : propGet level carrier value = value := by
  simp [propGet, h]

theorem propGet_mem {level : Nat} {carrier value : ZFSet}
    (h : value ∈ propSet level carrier) : propGet level carrier value ∈ carrier := by
  cases level with
  | zero =>
    have ⟨raw, hraw, _⟩ := mem_squash.mp h
    exact Classical.epsilon_spec ⟨raw, hraw⟩
  | succ level => simpa [propGet] using h

theorem propVal_propGet {level : Nat} {carrier value : ZFSet}
    (h : value ∈ propSet level carrier) :
    propVal level (propGet level carrier value) = value := by
  cases level with
  | zero =>
    have ⟨_, _, hvalue⟩ := mem_squash.mp h
    simpa using hvalue.symm
  | succ level => simp [propGet]

theorem propSet_mem_sort {level : Nat} {carrier : ZFSet}
    (h : ∀ k : Nat, level = k + 1 → carrier ∈ U_ k) :
    propSet level carrier ∈ S_ level := by
  cases level with
  | zero => exact squash_mem_truth carrier
  | succ _ => exact h _ rfl

theorem propSet_eq_self_of_mem_sort {level : Nat} {carrier : ZFSet}
    (h : carrier ∈ S_ level) : propSet level carrier = carrier := by
  cases level with
  | zero =>
    rcases mem_truth.mp h with rfl | rfl
    · exact squash_falsum
    · exact squash_eq_verum proof_mem_verum
  | succ level => simp

theorem propVal_eq_self_of_mem {level : Nat} {carrier value : ZFSet}
    (hcarrier : carrier ∈ S_ level) (hvalue : value ∈ carrier) :
    propVal level value = value := by
  cases level with
  | zero =>
    rw [propVal_zero]
    exact (mem_verum.mp (eq_verum_of_mem hcarrier hvalue ▸ hvalue)).symm
  | succ level => simp

end Metalean

