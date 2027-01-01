import MetaleanExt.StructSemantics.SetUniverse

/-!
# Two definitions of a universe of sets

`SetUniverse` has one field for unions of families. The package `IterativeSets` has two fields in its place: the union of an element, and
replacement for a function on all sets. `setUniverse_iff_replacement` says that the two definitions agree, field by field as they are
written there, and `setChain_iff_replacement` says the same for chains. The definitions of a chain and of an infinite chain are the same in both.
-/

set_option autoImplicit false

universe u

open ZFSet

namespace SetUniverses

/-- The fields of `IterativeSets.SetUniverse`: transitive, with `ω`, closed under power set, union and replacement. -/
structure SetUniverseR (U : ZFSet.{u}) : Prop where
  mem_of_mem : ∀ {x y : ZFSet.{u}}, x ∈ U → y ∈ x → y ∈ U
  omega_mem : omega ∈ U
  powerset_mem : ∀ {x : ZFSet.{u}}, x ∈ U → powerset x ∈ U
  sUnion_mem : ∀ {x : ZFSet.{u}}, x ∈ U → x.sUnion ∈ U
  replacement : ∀ {a : ZFSet.{u}} (f : ZFSet.{u} → ZFSet.{u}), a ∈ U → (∀ x ∈ a, f x ∈ U) → ∃ b ∈ U, ∀ y, y ∈ b ↔ ∃ x ∈ a, f x = y

/-- **The two definitions of a universe of sets agree.** -/
theorem setUniverse_iff_replacement {U : ZFSet.{u}} : SetUniverse U ↔ SetUniverseR U := by
  constructor
  · intro h
    refine ⟨fun hx hy => h.trans _ hx hy, h.omega_mem, fun hx => h.powerset_mem _ hx, fun {x} hx => ?_, fun {a} f ha hf => ?_⟩
    · have := h.union_mem x hx (fun i => i.1) fun i => h.trans _ hx i.2
      convert this using 2
      ext z
      simp [mem_range]
    · exact ⟨_, h.range_mem ha (fun i => f i.1) fun i => hf _ i.2, fun y => by simp [mem_range]⟩
  · intro h
    refine ⟨fun x hx y hy => h.mem_of_mem hx hy, h.omega_mem, fun x hx => h.powerset_mem hx, fun x hx f hf => h.sUnion_mem ?_⟩
    classical
    obtain ⟨b, hb, he⟩ := h.replacement (fun y => if hy : y ∈ x then f ⟨y, hy⟩ else ∅) hx fun y hy => by
      simpa [hy] using hf ⟨y, hy⟩
    convert hb using 1
    ext z
    rw [he, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, by simp [hy]⟩

/-- The two definitions of a chain agree. -/
theorem setChain_iff_replacement {k : ℕ} {U : ℕ → ZFSet.{u}} :
    SetChain k U ↔ (∀ i < k, SetUniverseR (U i)) ∧ ∀ i, i + 1 < k → U i ∈ U (i + 1) :=
  ⟨fun h => ⟨fun i hi => setUniverse_iff_replacement.1 (h.universe_at i hi), h.mem_succ⟩,
    fun h => ⟨fun i hi => setUniverse_iff_replacement.2 (h.1 i hi), h.2⟩⟩

end SetUniverses
