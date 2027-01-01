import Hydropus.Print.LinkBack
import Middle.Inline.Hyd.LoopKnot

/-!
# The frame numbers and the old names

The model of a module with jumps asks of the linked multiplication that its good answers do not depend on the numbers of the stack frames (`FrameFree`).

* **`frameFree_back`**: a function with this property has it under the old names of the symbols.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Loop
open Middle.Inline.Hyd (MemFn FrameFree ovfRt_cases)

namespace Hydropus.Rename

variable {G : Std.HashMap ByteArray Nat} {f : MemFn} {a : Array RuntimeValue} {m m₁ m₂ : MemoryState}

theorem fitsG_grow {r : MemoryState} (h : RcBig.Grow m r) (hf : FitsG G m) : FitsG G r := fun s i e =>
  (Array.getElem?_eq_some_iff.1 (h.objs i _ (Array.getElem?_eq_getElem (hf s i e)))).1

/-- A good answer is one for memories with other symbols. -/
theorem ovfRes_setG {r : MemoryState × Array RuntimeValue} (h : OvfRes a m r) (hm : FitsG m.globals m) (hf : FitsG G m) : OvfRes a (setG G m) (setG G r.1, r.2) where
  res := h.res
  mem := {
    grow := ⟨h.mem.grow.objs, h.mem.grow.ord, h.mem.grow.bytes, rfl⟩
    dead := h.mem.dead
    heap := fun hh => heapInv_setG (h.mem.heap ⟨hm, hh.2⟩) (fitsG_grow h.mem.grow hf) }
  depth := h.depth
  nla := h.nla

theorem ovfRes_keep {r : MemoryState × Array RuntimeValue} (h : OvfRes a m r) : Keep m r.1 := ⟨h.mem.grow.globals, fun i o e => ⟨o, h.mem.grow.objs i o e, rfl, rfl⟩⟩

theorem mr_globals {φ : Nat → Nat} (h : MR φ m₁ m₂) : m₂.globals = m₁.globals := by
  obtain ⟨⟨F, be, -⟩, -⟩ := h
  exact be.globals

theorem mr_setG {φ : Nat → Nat} (h : MR φ m₁ m₂) : MR φ (setG G m₁) (setG G m₂) := by
  obtain ⟨⟨F, be, hF⟩, hn⟩ := h
  exact ⟨⟨F, ⟨be.bytes, be.objects, rfl, be.heapLimit, be.depth⟩, hF⟩, hn⟩

theorem mr_fits {φ : Nat → Nat} (h : MR φ m₁ m₂) : FitsG G m₂ ↔ FitsG G m₁ := by
  unfold FitsG
  rw [h.size]

/-- **What a linked function gives does not depend on the frame numbers, also under the old names.** -/
theorem frameFree_back (hf : FrameFree f) : FrameFree (backH G f) := by
  classical
  intro φ hφ a m₁ m₂ hm
  rcases ovfRt_cases (backH G f) a m₁ with he | ⟨r, he, h1, h2⟩
  · rw [he]; exact .fail
  by_cases hfit : FitsG m₁.globals m₁ ∧ FitsG G m₁
  · have hfit₂ : FitsG m₂.globals m₂ ∧ FitsG G m₂ := by rw [mr_globals hm]; exact ⟨(mr_fits hm).2 hfit.1, (mr_fits hm).2 hfit.2⟩
    have e1 := h1
    unfold backH at e1
    rw [ite_eq_left hfit] at e1
    cases e : f a (setG G m₁) with
    | fail _ => rw [e] at e1; cases e1
    | ub _ => rw [e] at e1; cases e1
    | «ok» r' =>
      rw [e] at e1
      dsimp only at e1
      split at e1
      swap
      · cases e1
      rename_i k
      cases e1
      have hg : r'.1.globals = G := k.globals
      have o1 : OvfRes a (setG G m₁) r' := by
        have := ovfRes_setG h2 hfit.1 hfit.2
        have e3 : (setG G (setG m₁.globals r'.1), r'.2) = r' := by
          show (setG G r'.1, r'.2) = r'
          rw [← hg]; rfl
        exact e3 ▸ this
      have key := hf φ hφ a _ _ (mr_setG (G := G) hm)
      rw [(@ovfRt_iff ⟨f⟩ a _ _).2 ⟨e, o1⟩] at key
      rcases key with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, r₂, h, h', hv, hr⟩
      · cases h
      · rcases ovfRt_cases f a (setG G m₂) with h' | ⟨_, h', -⟩ <;> rw [h'] at h <;> cases h
      cases h
      obtain ⟨h3, o2⟩ := (@ovfRt_iff ⟨f⟩ a _ _).1 h'
      have e2 : backH G f a m₂ = .ok (setG m₂.globals r₂.1, r₂.2) := backH_ok hfit₂.1 hfit₂.2 (fun r h => by
        cases h3.symm.trans h; exact ovfRes_keep o2) h3
      have o3 : OvfRes a m₂ (setG m₂.globals r₂.1, r₂.2) := ovfRes_setG (G := m₂.globals) (m := setG G m₂) o2 hfit₂.2 hfit₂.1
      rw [he, (@ovfRt_iff ⟨backH G f⟩ a m₂ _).2 ⟨e2, o3⟩]
      refine .ok ⟨hv, ?_, hr.dep, hr.kl⟩
      have := mr_setG (G := m₁.globals) hr.mr
      rw [mr_globals hm]
      exact this
  · have hfit₂ : ¬ (FitsG m₂.globals m₂ ∧ FitsG G m₂) := by rw [mr_globals hm, mr_fits hm, mr_fits hm]; exact hfit
    have e1 : backH G f a m₁ = f a m₁ := by unfold backH; rw [ite_eq_right hfit]
    have e2 : backH G f a m₂ = f a m₂ := by unfold backH; rw [ite_eq_right hfit₂]
    have h3 : ∀ m, backH G f a m = f a m → @ovfRt ⟨backH G f⟩ a m = @ovfRt ⟨f⟩ a m := fun m e => by
      unfold ovfRt
      dsimp only
      rw [e]
    rw [h3 _ e1, h3 _ e2]
    exact hf φ hφ a m₁ m₂ hm

open PureVeir.Proof.Used (keepG) in
/-- The guard that the symbols stay (`keepG`) changes no good answer. -/
theorem frameFree_keepG (h : FrameFree f) : FrameFree (keepG f) := by
  have e : @ovfRt ⟨keepG f⟩ = @ovfRt ⟨f⟩ := by
    funext a m
    rcases ovfRt_cases f a m with h1 | ⟨r, h1, h2, h3⟩
    · rcases ovfRt_cases (keepG f) a m with h4 | ⟨r, h4, h5, h6⟩
      · rw [h1, h4]
      · exfalso
        have h7 : f a m = .ok r := by
          unfold keepG at h5
          split at h5
          · rename_i r' e
            split at h5
            · rw [e]; exact h5
            · cases h5
          · cases h5
          · cases h5
        rw [(@ovfRt_iff ⟨f⟩ a m r).2 ⟨h7, h6⟩] at h1
        cases h1
    · rw [h1]
      refine (@ovfRt_iff ⟨keepG f⟩ a m r).2 ⟨?_, h3⟩
      show keepG f a m = .ok r
      unfold keepG
      rw [h2]
      exact ite_eq_left h3.mem.grow.globals
  show PureVeir.Proof.Loop.Resp (@ovfRt ⟨keepG f⟩) (@ovfRt ⟨keepG f⟩)
  rw [e]
  exact h

end Hydropus.Rename
