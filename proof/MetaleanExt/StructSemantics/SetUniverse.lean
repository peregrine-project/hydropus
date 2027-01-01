import MetaleanExt.StructSemantics.Universe
import MetaleanExt.Compat.SetTheory.ZFC.VonNeumann

/-!
# Universes of sets, without cardinals

* `SetUniverse U`: the set `U` is transitive, contains `ω`, and is closed under power sets and under unions of families indexed by its
  elements (a Grothendieck universe with `ω`).
* `SetChain k U`: the first `k` sets of the sequence `U` are universes, each an element of the next.
* `InfiniteChain`: a sequence all of whose finite parts are such chains.
* `setUniverse_iff`: the universes of sets are the `V_κ` for `κ` inaccessible.
* `infiniteChain_iff`: an infinite chain exists iff there is a strictly increasing sequence of inaccessible cardinals. So a theorem with one
  premise is a theorem with the other.
* `setUniverse_type`: the sets of `ZFSet.{u}` are the elements of a universe in `ZFSet.{u + 1}`, with no assumption.
* `eightChain`: a chain of eight universes, with no assumption.

No cardinal and no ordinal occurs in the first three definitions.
-/

set_option autoImplicit false

universe u v

open Cardinal ZFSet

namespace SetUniverses

attribute [local instance 2000] Classical.allZFSetDefinable

/-- **A universe of sets.** -/
structure SetUniverse (U : ZFSet.{u}) : Prop where
  trans : U.IsTransitive
  omega_mem : omega ∈ U
  powerset_mem : ∀ x ∈ U, x.powerset ∈ U
  union_mem : ∀ x ∈ U, ∀ f : ↥x → ZFSet.{u}, (∀ i, f i ∈ U) → (range f).sUnion ∈ U

/-- The first `k` sets of `U` are universes, each an element of the next. -/
structure SetChain (k : ℕ) (U : ℕ → ZFSet.{u}) : Prop where
  universe_at : ∀ n < k, SetUniverse (U n)
  mem_succ : ∀ n, n + 1 < k → U n ∈ U (n + 1)

/-- **An infinite chain of universes of sets.** -/
def InfiniteChain : Prop := ∃ U : ℕ → ZFSet.{u}, ∀ k, SetChain k U

namespace SetUniverse

theorem one_ne : ({∅} : ZFSet.{u}) ≠ ∅ := fun h => notMem_empty (∅ : ZFSet.{u}) (by
  have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
  rwa [h] at this)

theorem one_mem : ({∅} : ZFSet.{u}) ∈ (powerset (powerset ∅) : ZFSet.{u}) :=
  mem_powerset.2 fun z hz => by rw [mem_singleton.1 hz]; exact mem_powerset.2 fun _ h => h

variable {U : ZFSet.{u}} (hU : SetUniverse U)
include hU

theorem mem_of_subset {x y : ZFSet.{u}} (h : x ⊆ y) (hy : y ∈ U) : x ∈ U :=
  hU.trans _ (hU.powerset_mem y hy) (mem_powerset.2 h)

theorem empty_mem : (∅ : ZFSet.{u}) ∈ U := hU.trans _ hU.omega_mem omega_zero

theorem singleton_mem {x : ZFSet.{u}} (h : x ∈ U) : ({x} : ZFSet.{u}) ∈ U :=
  hU.mem_of_subset (fun z hz => by rw [mem_singleton.1 hz]; exact mem_powerset.2 fun _ h => h) (hU.powerset_mem x h)

theorem range_mem {x : ZFSet.{u}} (h : x ∈ U) (f : ↥x → ZFSet.{u}) (hf : ∀ i, f i ∈ U) : range f ∈ U := by
  have := hU.union_mem x h (fun i => {f i}) fun i => hU.singleton_mem (hf i)
  convert this using 1
  ext z
  simp [mem_sUnion, mem_range, eq_comm]

theorem insert_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : ({x, y} : ZFSet.{u}) ∈ U := by
  classical
  have h2 : (powerset (powerset ∅) : ZFSet.{u}) ∈ U := hU.powerset_mem _ (hU.powerset_mem _ hU.empty_mem)
  have := hU.range_mem h2 (fun i => if i.1 = ∅ then x else y) fun i => by split <;> assumption
  convert this using 1
  ext z
  simp only [mem_pair, mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨∅, by simp⟩, by simp⟩
    · exact ⟨⟨{∅}, one_mem⟩, ite_eq_right one_ne⟩
  · rintro ⟨i, rfl⟩
    split <;> simp

theorem pair_mem {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : pair x y ∈ U :=
  hU.insert_mem (hU.singleton_mem hx) (hU.insert_mem hx hy)

/-! ## The types of the size of an element -/

omit hU in
/-- A type is small if it has the size of an element of `U`. -/
def Sm (U : ZFSet.{u}) (X : Type u) : Prop := ∃ c : ↥U, Nonempty (Shrink.{u} ↥c.1 ≃ X)

/-- A type that embeds in an element of `U` is small. -/
theorem sm_of_inj {X : Type u} {s : ZFSet.{u}} (hs : s ∈ U) (f : X → ZFSet.{u}) (hf : ∀ x, f x ∈ s) (hi : Function.Injective f) :
    Sm U X := by
  classical
  refine ⟨⟨ZFSet.sep (fun z => ∃ x, f x = z) s, hU.mem_of_subset sep_subset hs⟩, ⟨(equivShrink _).symm.trans ?_⟩⟩
  exact (Equiv.ofBijective (fun x : X => (⟨f x, mem_sep.2 ⟨hf x, x, rfl⟩⟩ : ↥(ZFSet.sep (fun z => ∃ x, f x = z) s)))
    ⟨fun x y h => hi (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := (mem_sep.1 z.2).2
      exact ⟨x, Subtype.ext hx⟩⟩).symm

/-- The element of a set at an index. -/
noncomputable def el {c : ZFSet.{u}} (i : Shrink.{u} ↥c) : ZFSet.{u} := ((equivShrink _).symm i).1

omit hU in
theorem el_mem {c : ZFSet.{u}} (i : Shrink.{u} ↥c) : el i ∈ c := ((equivShrink _).symm i).2

omit hU in
theorem el_inj {c : ZFSet.{u}} {i j : Shrink.{u} ↥c} (h : el i = el j) : i = j := (equivShrink _).symm.injective (Subtype.ext h)

/-- A family indexed by an element has its range in `U`. -/
theorem range_el {a : ZFSet.{u}} (ha : a ∈ U) (f : Shrink.{u} ↥a → ZFSet.{u}) (hf : ∀ i, f i ∈ U) : range f ∈ U := by
  have := hU.range_mem ha (fun i => f (equivShrink _ i)) fun i => hf _
  convert this using 1
  ext z
  simp only [mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨(equivShrink _).symm i, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩

/-- The set of the pairs of a family. -/
theorem exists_sigma {a : ZFSet.{u}} (ha : a ∈ U) (B : Shrink.{u} ↥a → ↥U) :
    ∃ s ∈ U, ∀ i (j : Shrink.{u} ↥(B i).1), pair (el i) (el j) ∈ s := by
  refine ⟨(range fun i : Shrink.{u} ↥a => range fun j : Shrink.{u} ↥(B i).1 => pair (el i) (el j)).sUnion, ?_, fun i j => ?_⟩
  · have h : range (fun i : Shrink.{u} ↥a => range fun j : Shrink.{u} ↥(B i).1 => pair (el i) (el j)) ∈ U :=
      hU.range_el ha _ fun i => hU.range_el (B i).2 _ fun j =>
        hU.pair_mem (hU.trans _ ha (el_mem i)) (hU.trans _ (B i).2 (el_mem j))
    have := hU.union_mem _ h (fun i => i.1) fun i => hU.trans _ h i.2
    convert this using 2
    ext z
    simp [mem_range]
  · exact mem_sUnion.2 ⟨_, mem_range.2 ⟨i, rfl⟩, mem_range.2 ⟨j, rfl⟩⟩

omit hU in
/-- The finite ordinals. -/
noncomputable def fin : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (fin n) (fin n)

omit hU in
theorem fin_mem : ∀ n, fin.{u} n ∈ omega
  | 0 => omega_zero
  | n + 1 => omega_succ (fin_mem n)

omit hU in
theorem fin_inj : Function.Injective fin.{u} := by
  intro m
  induction m with
  | zero =>
    rintro (_ | n) h
    · rfl
    · have h0 : fin n ∈ fin.{u} (n + 1) := mem_insert _ _
      rw [← h] at h0
      exact absurd h0 (notMem_empty _)
  | succ m ih =>
    rintro (_ | n) h
    · have h0 : fin m ∈ fin.{u} (m + 1) := mem_insert _ _
      rw [h] at h0
      exact absurd h0 (notMem_empty _)
    · rw [ih (insert_self_inj h)]

/-- **A universe of sets is a universe of types**: the codes are its elements. -/
noncomputable def toUniverse : Metalean.StructSemantics.StructuralSet.Universe.{u} where
  U := Shrink.{u} ↥U
  El c := Shrink.{u} ↥(((equivShrink _).symm c).1)
  nat := by
    obtain ⟨c, h⟩ := hU.sm_of_inj (X := ULift.{u} ℕ) hU.omega_mem (fun n => fin n.down) (fun n => fin_mem _)
      fun m n h => ULift.down_injective (fin_inj h)
    exact ⟨equivShrink _ c, by simpa using h⟩
  prop := by
    classical
    obtain ⟨c, h⟩ := hU.sm_of_inj (X := ULift.{u} Prop) (hU.powerset_mem _ (hU.powerset_mem _ hU.empty_mem))
      (fun p => if p.down then ∅ else {∅}) (fun p => by split; exacts [mem_powerset.2 (empty_subset _), one_mem]) fun p q h => by
        have h0 := one_ne.{u}
        by_cases hp : p.down <;> by_cases hq : q.down <;> simp only [hp, hq, ite_true, ite_false] at h
        · exact ULift.down_injective (propext ⟨fun _ => hq, fun _ => hp⟩)
        · exact absurd h.symm h0
        · exact absurd h h0
        · exact ULift.down_injective (propext ⟨fun h => absurd h hp, fun h => absurd h hq⟩)
    exact ⟨equivShrink _ c, by simpa using h⟩
  proof p := by
    obtain ⟨c, h⟩ := hU.sm_of_inj (X := ULift.{u} (PLift p)) (hU.singleton_mem hU.empty_mem) (fun _ => ∅) (fun _ => mem_singleton.2 rfl)
      fun _ _ _ => Subsingleton.elim _ _
    exact ⟨equivShrink _ c, by simpa using h⟩
  sigma a B := by
    obtain ⟨s, hs, hp⟩ := hU.exists_sigma ((equivShrink _).symm a).2 fun i => (equivShrink _).symm (B i)
    obtain ⟨c, h⟩ := hU.sm_of_inj hs (fun x : Σ i, Shrink.{u} ↥(((equivShrink _).symm (B i)).1) => pair (el x.1) (el x.2))
      (fun x => hp x.1 x.2) fun x y h => by
        obtain ⟨i, x⟩ := x
        obtain ⟨j, y⟩ := y
        obtain ⟨h1, h2⟩ := pair_inj.1 h
        obtain rfl : i = j := el_inj h1
        obtain rfl : x = y := el_inj h2
        rfl
    exact ⟨equivShrink _ c, by simpa using h⟩
  pi a B := by
    obtain ⟨s, hs, hp⟩ := hU.exists_sigma ((equivShrink _).symm a).2 fun i => (equivShrink _).symm (B i)
    obtain ⟨c, h⟩ := hU.sm_of_inj (hU.powerset_mem s hs)
      (fun g : ∀ i, Shrink.{u} ↥(((equivShrink _).symm (B i)).1) => range fun i => pair (el i) (el (g i)))
      (fun g => mem_powerset.2 fun z hz => by
        obtain ⟨i, rfl⟩ := mem_range.1 hz
        exact hp i (g i)) fun g g' h => funext fun i => by
        have hm : pair (el i) (el (g i)) ∈ range fun i => pair (el i) (el (g' i)) := by
          rw [← show (range fun i => pair (el i) (el (g i))) = range fun i => pair (el i) (el (g' i)) from h]
          exact mem_range.2 ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := mem_range.1 hm
        obtain ⟨h1, h2⟩ := pair_inj.1 hj
        obtain rfl := el_inj h1
        exact (el_inj h2).symm
    exact ⟨equivShrink _ c, by simpa using h⟩

/-- The inaccessible cardinal of a universe of sets. -/
theorem exists_card : ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ ∀ X : Type u, Sm U X ↔ #X < κ := by
  obtain ⟨κ, h1, h2⟩ := hU.toUniverse.exists_inaccessible
  refine ⟨κ, h1, fun X => Iff.trans ⟨fun ⟨c, h⟩ => ⟨equivShrink _ c, ?_⟩, fun ⟨c, h⟩ => ⟨(equivShrink _).symm c, h⟩⟩ (h2 X)⟩
  show Nonempty (Shrink.{u} ↥(((equivShrink _).symm (equivShrink _ c)).1) ≃ X)
  simpa using h

/-- A universe of sets is a `V_κ`. -/
theorem eq_vonNeumann : ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ U = V_ κ.ord := by
  obtain ⟨κ, hκ, hs⟩ := hU.exists_card
  -- each stage below `κ` is an element
  have key : ∀ o : Ordinal.{u}, o < κ.ord → V_ o ∈ U := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      intro ho
      obtain ⟨c, ⟨e⟩⟩ := (hs o.ToType).2 (by rw [mk_toType]; exact lt_ord.1 ho)
      let g : Shrink.{u} ↥c.1 → ZFSet.{u} := fun i => (V_ (Ordinal.ToType.mk.symm (e i)).1).powerset
      have hg : ∀ i, g i ∈ U := fun i =>
        hU.powerset_mem _ (ih _ (Ordinal.ToType.mk.symm (e i)).2 ((Ordinal.ToType.mk.symm (e i)).2.trans ho))
      have h := hU.range_el c.2 g hg
      have h' : (range g).sUnion ∈ U := by
        have := hU.union_mem _ h (fun i => i.1) fun i => hU.trans _ h i.2
        convert this using 2
        ext z
        simp [mem_range]
      refine hU.mem_of_subset (fun z hz => ?_) h'
      have hz' := mem_vonNeumann.1 hz
      refine mem_sUnion.2 ⟨_, mem_range.2 ⟨e.symm (Ordinal.ToType.mk ⟨z.rank, hz'⟩), rfl⟩, ?_⟩
      simp only [g, Equiv.apply_symm_apply, OrderIso.symm_apply_apply]
      exact mem_powerset.2 fun y hy => mem_vonNeumann.2 (rank_lt_of_mem hy)
  refine ⟨κ, hκ, ZFSet.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- the rank of an element is below `κ`, by induction on membership
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      have h1 : x ⊆ V_ κ.ord := fun y hy => ih y hy (hU.trans _ hx hy)
      have h2 : #(Shrink.{u} ↥x) < κ := (hs _).1 ⟨⟨x, hx⟩, ⟨Equiv.refl _⟩⟩
      have h3 := image_mem_vonNeumann_of_lt_cof (f := id) (isSuccLimit_ord hκ.aleph0_lt.le)
        (by rw [hκ.isRegular.cof_ord]; exact h2) h1
      rwa [show image id x = x from ZFSet.ext fun z => by simp] at h3
  · have hr := mem_vonNeumann.1 hx
    have hl := isSuccLimit_ord hκ.aleph0_lt.le
    exact hU.trans _ (key _ (hl.succ_lt hr)) (mem_vonNeumann.2 (Order.lt_succ _))

end SetUniverse

/-- **The universes of sets are the `V_κ` for `κ` inaccessible.** -/
theorem setUniverse_iff {U : ZFSet.{u}} : SetUniverse U ↔ ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ U = V_ κ.ord := by
  refine ⟨fun h => h.eq_vonNeumann, ?_⟩
  rintro ⟨κ, hκ, rfl⟩
  have hl := isSuccLimit_ord hκ.aleph0_lt.le
  exact ⟨isTransitive_vonNeumann _, omega_mem_vonNeumann (by rw [← ord_aleph0]; exact ord_lt_ord.2 hκ.aleph0_lt),
    fun x hx => powerset_mem_vonNeumann hl hx, fun x hx f hf => sUnion_mem_vonNeumann (range_mem_of_mem_vonNeumann hκ hx hf)⟩

/-- **An infinite chain of universes of sets is a strictly increasing sequence of inaccessible cardinals.** -/
theorem infiniteChain_iff :
    InfiniteChain.{u} ↔ ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible := by
  constructor
  · rintro ⟨U, h⟩
    choose κ hκ hU using fun n => ((h (n + 1)).universe_at n n.lt_succ_self).eq_vonNeumann
    refine ⟨κ, strictMono_nat_of_lt_succ fun n => ?_, hκ⟩
    have := (h (n + 2)).mem_succ n (Nat.lt_succ_self _)
    rw [hU, hU, vonNeumann_mem_vonNeumann_iff] at this
    exact ord_lt_ord.1 this
  · rintro ⟨κ, hm, hi⟩
    exact ⟨fun n => V_ (κ n).ord, fun k => ⟨fun n _ => setUniverse_iff.2 ⟨κ n, hi n, rfl⟩,
      fun n _ => vonNeumann_mem_vonNeumann_iff.2 (ord_lt_ord.2 (hm n.lt_succ_self))⟩⟩

/-- The premise of a theorem over a tower of cardinals, from a chain of universes of sets. -/
theorem InfiniteChain.elim {p : Prop} (h : InfiniteChain.{u})
    (H : ∀ κ : ℕ → Cardinal.{u}, StrictMono κ → (∀ n, (κ n).IsInaccessible) → p) : p :=
  let ⟨κ, hm, hi⟩ := infiniteChain_iff.1 h
  H κ hm hi

/-- **Lean's own universes give universes of sets**, with no assumption. -/
theorem setUniverse_type : SetUniverse (V_ (univ.{u, u + 1}).ord) := setUniverse_iff.2 ⟨_, .univ, rfl⟩

theorem univ_lt_univ : univ.{u, max (u + 2) v} < univ.{u + 1, max (u + 2) v} := by
  have h := Cardinal.lift_lt_univ'.{u + 1, max (u + 2) v} univ.{u, u + 1}
  rwa [Cardinal.lift_univ] at h

/-- The cardinalities of `Type 0, …, Type 7`, then constant. -/
noncomputable def eightCards : ℕ → Cardinal.{8}
  | 0 => univ.{0, 8}
  | 1 => univ.{1, 8}
  | 2 => univ.{2, 8}
  | 3 => univ.{3, 8}
  | 4 => univ.{4, 8}
  | 5 => univ.{5, 8}
  | 6 => univ.{6, 8}
  | _ + 7 => univ.{7, 8}

/-- **A chain of eight universes of sets, with no assumption.** The same proof gives each fixed length. -/
theorem eightChain : ∃ U : ℕ → ZFSet.{8}, SetChain 8 U := by
  refine ⟨fun n => V_ (eightCards n).ord, fun n _ => setUniverse_iff.2 ⟨_, ?_, rfl⟩, fun n hn =>
    vonNeumann_mem_vonNeumann_iff.2 (ord_lt_ord.2 ?_)⟩
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact .univ
  · match n, hn with
    | 0, _ => exact univ_lt_univ.{0, 8}
    | 1, _ => exact univ_lt_univ.{1, 8}
    | 2, _ => exact univ_lt_univ.{2, 8}
    | 3, _ => exact univ_lt_univ.{3, 8}
    | 4, _ => exact univ_lt_univ.{4, 8}
    | 5, _ => exact univ_lt_univ.{5, 8}
    | 6, _ => exact univ_lt_univ.{6, 8}
    | n + 7, h => exact absurd h (by omega)

end SetUniverses
