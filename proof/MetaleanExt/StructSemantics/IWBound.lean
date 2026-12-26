module

public import MetaleanExt.StructSemantics.SmallModel
public import Mathlib.Data.W.Cardinal

/-!
# Indexed W-types below an inaccessible

`iwBound`: below an inaccessible `κ`, an indexed W-type whose shapes and positions are smaller than
`κ` is smaller than `κ` at each index, whatever the size of the index type. The indices reachable
from a root form a small set (`reach_small`); the trees at the root embed into a W-type of shapes
at reachable indices (`toW_injective`), which is small (`wtype_lt`).
-/

@[expose] public section

namespace Metalean.StructSemantics

universe u

open Cardinal

variable {κ : Cardinal.{u}}

/-- A W-type with shapes and arities below an inaccessible is below it. -/
theorem wtype_lt (hκ : κ.IsInaccessible) {α : Type u} {β : α → Type u} (hα : #α < κ)
    (hβ : ∀ a, #(β a) < κ) : #(WType β) < κ := by
  have hσ : #(Σ a, β a) < κ := by
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_lt_lift_of_isRegular hκ.isRegular (by rw [Cardinal.lift_id]; exact hα) hβ
  set μ := max #(Σ a, β a) ℵ₀ with hμdef
  set ν := max #α ℵ₀ with hνdef
  have hμ : μ < κ := max_lt hσ hκ.aleph0_lt
  have hν : ν < κ := max_lt hα hκ.aleph0_lt
  have hμ0 : ℵ₀ ≤ μ := le_max_right _ _
  have hν0 : ℵ₀ ≤ ν := le_max_right _ _
  set lam := ν ^ μ with hlamdef
  have hlam : lam < κ :=
    calc ν ^ μ ≤ (2 ^ ν) ^ μ := power_le_power_right (cantor ν).le
      _ = 2 ^ (ν * μ) := power_mul.symm
      _ < κ := hκ.isStrongLimit.isStrongPrelimit (mul_lt_of_lt hκ.aleph0_lt.le hν hμ)
  have hν_ne : ν ≠ 0 := (aleph0_pos.trans_le hν0).ne'
  have hlam_ne : lam ≠ 0 := power_ne_zero _ hν_ne
  have hνlam : ν ≤ lam := self_le_power ν (one_le_aleph0.trans hμ0)
  have hlamμ : lam ^ μ = lam := by
    rw [hlamdef, ← power_mul, mul_eq_self hμ0]
  refine (WType.cardinalMk_le_of_le ?_).trans_lt hlam
  calc (sum fun a => lam ^ #(β a)) ≤ sum fun _ : α => lam ^ μ :=
        sum_le_sum _ _ fun a => power_le_power_left hlam_ne
          (le_max_of_le_left (mk_le_of_injective (f := fun b : β a => (⟨a, b⟩ : Σ a, β a))
            fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2))
    _ = #α * lam ^ μ := sum_const' _ _
    _ = #α * lam := by rw [hlamμ]
    _ ≤ max #α lam := mul_le_max_of_aleph0_le_right (hν0.trans hνlam)
    _ = lam := max_eq_right ((le_max_left _ _).trans hνlam)

section reach

variable {X : Type u} {A : X → Type u} {B : (x : X) → A x → Type u}
  (src : (x : X) → (a : A x) → B x a → X)

/-- The indices reachable from `x₀`. -/
inductive Reach (x₀ : X) : X → Prop
  | base : Reach x₀ x₀
  | step {y : X} (a : A y) (b : B y a) : Reach x₀ y → Reach x₀ (src y a b)

/-- The indices reachable in at most `n` steps. -/
def layer (x₀ : X) : ℕ → Set X
  | 0 => {x₀}
  | n + 1 => layer x₀ n ∪ {z | ∃ y ∈ layer x₀ n, ∃ (a : A y) (b : B y a), z = src y a b}

variable {src}

theorem reach_layer {x₀ y : X} (h : Reach src x₀ y) : ∃ n, y ∈ layer src x₀ n := by
  induction h with
  | base => exact ⟨0, rfl⟩
  | step a b _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨_, hn, a, b, rfl⟩⟩

theorem layer_small (hκ : κ.IsInaccessible) (hA : ∀ x, #(A x) < κ) (hB : ∀ x a, #(B x a) < κ)
    (x₀ : X) : ∀ n, #(layer src x₀ n) < κ
  | 0 => by
    change #({x₀} : Set X) < κ
    rw [Cardinal.mk_singleton]
    exact one_lt_aleph0.trans hκ.aleph0_lt
  | n + 1 => by
    have ih := layer_small hκ hA hB x₀ n
    let L := layer src x₀ n
    have hsig : #(Σ y : L, Σ a : A y.1, B y.1 a) < κ := by
      rw [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular hκ.isRegular (by rw [Cardinal.lift_id]; exact ih)
        fun y => ?_
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_lt_lift_of_isRegular hκ.isRegular
        (by rw [Cardinal.lift_id]; exact hA _) fun a => hB _ a
    let f : L ⊕ (Σ y : L, Σ a : A y.1, B y.1 a) → layer src x₀ (n + 1) := fun
      | .inl y => ⟨y.1, Or.inl y.2⟩
      | .inr ⟨y, a, b⟩ => ⟨src y.1 a b, Or.inr ⟨y.1, y.2, a, b, rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨z, hz | ⟨y, hy, a, b, rfl⟩⟩
      · exact ⟨.inl ⟨z, hz⟩, rfl⟩
      · exact ⟨.inr ⟨⟨y, hy⟩, a, b⟩, rfl⟩
    refine (Cardinal.mk_le_of_surjective hf).trans_lt ?_
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact add_lt_of_lt hκ.aleph0_lt.le ih hsig

/-- **The reachable indices form a small set.** -/
theorem reach_small (hκ : κ.IsInaccessible) (hA : ∀ x, #(A x) < κ) (hB : ∀ x a, #(B x a) < κ)
    (x₀ : X) : #{y // Reach src x₀ y} < κ := by
  have hsig : #(Σ n : ULift.{u} ℕ, layer src x₀ n.down) < κ := by
    rw [Cardinal.mk_sigma]
    refine Cardinal.sum_lt_lift_of_isRegular hκ.isRegular ?_ fun n => layer_small hκ hA hB x₀ _
    rw [Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat]
    simpa using hκ.aleph0_lt
  let g : {y // Reach src x₀ y} → Σ n : ULift.{u} ℕ, layer src x₀ n.down := fun y =>
    ⟨⟨(reach_layer y.2).choose⟩, y.1, (reach_layer y.2).choose_spec⟩
  have hg : Function.Injective g := by
    intro y y' h
    have := congrArg (fun q : Σ n : ULift.{u} ℕ, layer src x₀ n.down => q.2.1) h
    exact Subtype.ext this
  exact (Cardinal.mk_le_of_injective hg).trans_lt hsig

variable (src) (x₀ : X)

/-- Trees at reachable indices as trees of a W-type of shapes at reachable indices. -/
noncomputable def toW {y : X} (t : IW A B src y) : Reach src x₀ y →
    WType (fun p : (Σ z : {z // Reach src x₀ z}, A z.1) => B p.1.1 p.2) :=
  IW.rec (motive := fun y _ => Reach src x₀ y →
      WType (fun p : (Σ z : {z // Reach src x₀ z}, A z.1) => B p.1.1 p.2))
    (fun y a _ ih hy => WType.mk ⟨⟨y, hy⟩, a⟩ fun b => ih b (Reach.step a b hy)) t

theorem toW_injective {y : X} (t : IW A B src y) :
    ∀ (hy : Reach src x₀ y) (t' : IW A B src y), toW src x₀ t hy = toW src x₀ t' hy → t = t' := by
  induction t with
  | sup y a f ih =>
    intro hy t' h
    cases t' with
    | sup _ a' f' =>
      simp only [toW] at h
      injection h with h1 h2
      have ha : a = a' := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
      subst ha
      have h2' := eq_of_heq h2
      have hf : f = f' := funext fun b => ih b (Reach.step a b hy) (f' b) (congrFun h2' b)
      rw [hf]

end reach

/-- **Indexed W-types below an inaccessible are below it.** -/
theorem iwBound (hκ : κ.IsInaccessible) : IWBound κ := by
  intro X A B src hA hB x
  have hα : #(Σ z : {z // Reach src x z}, A z.1) < κ := by
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_lt_lift_of_isRegular hκ.isRegular
      (by rw [Cardinal.lift_id]; exact reach_small hκ hA hB x) fun z => hA _
  have hW := wtype_lt hκ hα (β := fun p => B p.1.1 p.2) fun p => hB _ _
  exact (Cardinal.mk_le_of_injective (f := fun t => toW src x t .base)
    fun t t' h => toW_injective src x t .base t' h).trans_lt hW

end Metalean.StructSemantics
