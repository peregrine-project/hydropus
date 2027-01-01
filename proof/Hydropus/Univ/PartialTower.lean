import Hydropus.Univ.PartialBlock
import MetaleanExt.StructSemantics.IWBound
import MetaleanExt.StructSemantics.SetUniverse

/-!
# Models from finitely many universes

`towerModel κ` for a sequence `κ` of inaccessible cardinals that is monotone, not strictly: the levels `ℓ + 1` with `κ ℓ < κ (ℓ + 1)`, and `0`,
are the good ones. `chainModel`: `k + 1` universes of sets, each a member of the next, give a model in which the levels `≤ k` are good. The
sequence continues with the last cardinal.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean

/-- The level `ℓ` has a universe in the model of `κ`. -/
def Pm.GoodAt (κ : ℕ → Cardinal.{u}) (ℓ : ℕ) : Prop := ∀ j, ℓ = j + 1 → κ j < κ (j + 1)

partial_source MetaleanExt.StructSemantics.Existence all
  skip small_code mk_below arrow_lt arrow_le sigma_le K U El el_zero_subsingleton D exists_model exists_model_of_tower with
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"
  "hm.monotone (" => "hm ("
  "theorem mk_U_lt (ℓ : ℕ) :" => "theorem mk_U_lt (ℓ : ℕ) (hg : GoodAt κ ℓ) :"
  "(hm j.lt_succ_self)" => "(hg j rfl)"
  "∃ s : K κ n, Nonempty (Iio s ≃ U κ n) :=\n  small_code (κ := κ n) (U κ n) (mk_U_lt hm hi n)" =>
    "∃ s : K κ n, (GoodAt κ n → Nonempty (Iio s ≃ U κ n)) ∧ (¬ GoodAt κ n → IsEmpty (Iio s)) := by
  by_cases hg : GoodAt κ n
  · obtain ⟨s, h⟩ := small_code (κ := κ n) (U κ n) (mk_U_lt hm hi n hg)
    exact ⟨s, fun _ => h, fun h' => (h' hg).elim⟩
  · obtain ⟨s, ⟨e⟩⟩ := small_code (κ := κ n) PEmpty (by simpa using aleph0_pos.trans_le (aleph0_le hm hi n))
    exact ⟨s, fun h => (hg h).elim, fun _ => e.isEmpty⟩"
  "univEquiv := fun n => (Classical.choose_spec (hs κ hm hi n)).some" =>
    "Good := GoodAt κ
  good_zero := fun _ h => nomatch h
  univEquiv := fun n hg => ((Classical.choose_spec (hs κ hm hi n)).1 hg).some
  univ_empty := fun n hg => (Classical.choose_spec (hs κ hm hi n)).2 hg"

partial_source MetaleanExt.StructSemantics.ExistenceQuot all skip towerQuot with
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"

namespace Pm.Metalean.StructSemantics

open _root_.Metalean.StructSemantics _root_.Metalean.StructSemantics.Tower Tower Cardinal

variable (κ : ℕ → Cardinal.{u}) (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The quotient codes of the model of a sequence. -/
noncomputable def towerQuot : QuotModel (towerModel κ hm hi) :=
  ⟨fun {ℓ} A r => Tower.quotCode κ hm hi ℓ A r, fun {ℓ} A r => Tower.quotCodeE κ hm hi ℓ A r, fun {ℓ} A r => Tower.quotCodeM κ hm hi ℓ A r,
    fun {ℓ} A r => Tower.quotCodeME κ hm hi ℓ A r⟩

/-- The small types of the model of a sequence. -/
noncomputable def towerSmall : SmallModel (towerModel κ hm hi) :=
  ⟨fun k X => #X < κ k, fun h A => Tower.mk_El_lt hm hi h A, fun _ hf hY => (mk_le_of_injective hf).trans_lt hY,
    fun hX hY => by rw [mk_sigma]; exact sum_lt_lift_of_isRegular (hi _).isRegular (by rwa [lift_id]) hY,
    fun k => (mk_lt_aleph0 (α := PUnit)).trans_le (Tower.aleph0_le hm hi k), fun k n => (mk_lt_aleph0 (α := ULift (Fin n))).trans_le (Tower.aleph0_le hm hi k), fun hA hB x => iwBound (hi _) hA hB x,
    fun {k X} h => ((Classical.choose (small_code (κ := κ k) X h), Classical.choose (small_code (κ := κ k) X h)) : K κ k × K κ k),
    fun {k X} h => (Classical.choose_spec (small_code (κ := κ k) X h)).some⟩

/-- **`k + 1` universes of sets give a model in which the levels `≤ k` have universes.** -/
theorem exists_chainModel {k : ℕ} {U : ℕ → ZFSet.{u}} (h : SetUniverses.SetChain (k + 1) U) :
    ∃ M : StructModel.{u}, Nonempty (QuotModel M) ∧ Nonempty (SmallModel M) ∧ ∀ ℓ ≤ k, M.Good ℓ := by
  choose κ hκ hU using fun n : ℕ => (h.universe_at (min n k) (by omega)).eq_vonNeumann
  have hlt : ∀ n < k, κ n < κ (n + 1) := fun n hn => by
    have := h.mem_succ n (by omega)
    have e1 := hU n
    have e2 := hU (n + 1)
    rw [Nat.min_eq_left (by omega)] at e1 e2
    rw [e1, e2, ZFSet.vonNeumann_mem_vonNeumann_iff] at this
    exact ord_lt_ord.1 this
  have hm : Monotone κ := monotone_nat_of_le_succ fun n => by
    by_cases hn : n < k
    · exact (hlt n hn).le
    · have := (hU n).symm.trans ((congrArg U (by omega)).trans (hU (n + 1)))
      exact ord_le_ord.1 (ZFSet.vonNeumann_subset_vonNeumann_iff.1 this.subset)
  exact ⟨towerModel κ hm hκ, ⟨towerQuot κ hm hκ⟩, ⟨towerSmall κ hm hκ⟩, fun ℓ hℓ j hj => hlt j (by omega)⟩

end Pm.Metalean.StructSemantics
