import NaturalModel.HRelStruct.Inst

/-!
# The relational reading of `propext` at the parametric pair

At `parS`, an admissible relation
between two propositions `p₁ : M₁.U 0`, `p₂ : M₂.U 0` is an Aczel function on the codes of their
members (at most the code of `none`) with values in `T.W 0 = {∅, {∅}}`. Hence:

* `parS_rel_prop_eq`: two admissible relations at the same propositions that hold of the pair of
  proofs `(none, none)` together are equal (`propext` in the relational reading: related `Iff`
  proofs give exactly this hypothesis, and the relational `Eq` then holds of the identical
  witnesses `R_a = R_b`);
* `parS_rel_prop_eq_of_iff`: the same at propositions `a₁ ↔ b₁`, `a₂ ↔ b₂` (the codes coincide by
  Metalean's `StructModel.prop_ext`).

No bijection condition at `Prop` is used. With merely unique witnesses (the law
`HLaws.prop`) the conclusion would fail for two singletons `{w} ≠ {w'}`; the canonical witness
`∅` (`T.W 0`) is what makes the relations equal.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet NaturalModel.SetModel

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

variable {T : WTower.{w}} {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}} {code₂ : M₂.Obj → ZFSet.{w}}
  {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
  {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y}

/-- The codes of the members of a proposition are at most the code of `none`. -/
theorem eq_code_none_of_mem_codesOf {M : StructModel.{w}} {code : M.Obj → ZFSet.{w}} {p : M.U 0}
    {a : ZFSet.{w}} (ha : a ∈ codesOf M code ⟨0, p⟩) : a = code none := by
  obtain ⟨x, rfl⟩ := mem_codesOf.1 ha
  rw [M.enc_zero rfl]

theorem eq_of_mem_truth_iff {u v : ZFSet.{w}} (hu : u ∈ truth) (hv : v ∈ truth)
    (h : (∃ z, z ∈ u) ↔ (∃ z, z ∈ v)) : u = v := by
  rcases mem_truth.1 hu with rfl | rfl <;> rcases mem_truth.1 hv with rfl | rfl
  · rfl
  · exact absurd (h.2 ⟨_, proof_mem_verum⟩) (by simp)
  · exact absurd (h.1 ⟨_, proof_mem_verum⟩) (by simp)
  · rfl

/-- **`propext` in the relational reading** at the parametric pair: two admissible relations at
the same propositions that hold of the pair of proofs together are equal. -/
theorem parS_rel_prop_eq {p₁ : M₁.U 0} {p₂ : M₂.U 0} {Ra Rb : ZFSet.{w}}
    (hRa : Ra ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).U 0 p₁ p₂)
    (hRb : Rb ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).U 0 p₁ p₂)
    (h : (∃ z, z ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).witAt Ra none none) ↔
      (∃ z, z ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).witAt Rb none none)) : Ra = Rb := by
  dsimp only [parS] at hRa hRb
  unfold relSetW at hRa hRb
  rw [← aczel_lam_app_pi hRa, ← aczel_lam_app_pi hRb]
  refine Aczel.lam_congr fun x hx => ?_
  have ka := aczel_app_mem_pi hRa hx
  have kb := aczel_app_mem_pi hRb hx
  rw [← aczel_lam_app_pi ka, ← aczel_lam_app_pi kb]
  refine Aczel.lam_congr fun y hy => ?_
  have ua := aczel_app_mem_pi ka hy
  have ub := aczel_app_mem_pi kb hy
  rw [T.zero] at ua ub
  refine eq_of_mem_truth_iff ua ub ?_
  rw [eq_code_none_of_mem_codesOf hx, eq_code_none_of_mem_codesOf hy]
  exact h

/-- The same at propositions with equal truth values in each model (`propext`'s premise). -/
theorem parS_rel_prop_eq_of_iff {a₁ b₁ : M₁.U 0} {a₂ b₂ : M₂.U 0}
    (h₁ : Nonempty (M₁.El a₁) ↔ Nonempty (M₁.El b₁))
    (h₂ : Nonempty (M₂.El a₂) ↔ Nonempty (M₂.El b₂)) {Ra Rb : ZFSet.{w}}
    (hRa : Ra ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).U 0 a₁ a₂)
    (hRb : Rb ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).U 0 b₁ b₂)
    (h : (∃ z, z ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).witAt Ra none none) ↔
      (∃ z, z ∈ (parS T M₁ M₂ code₁ code₂ inj₁ inj₂).witAt Rb none none)) : Ra = Rb := by
  obtain rfl := M₁.prop_ext h₁
  obtain rfl := M₂.prop_ext h₂
  exact parS_rel_prop_eq hRa hRb h

end NaturalModel.HRelStruct
