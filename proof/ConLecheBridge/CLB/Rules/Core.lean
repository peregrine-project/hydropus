import CLB.Fundamental

open Metalean.OldSet

/-!
# Rules of the set model:variables, symmetry, transitivity, sorts, conversion, proof irrelevance

One lemma per rule of Metalean's `Defeq`: from the fundamental property of the premises, the
fundamental property of the conclusion.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type v} [ConLeche.SetTheory V] {ζ : Sigs}
  (ε : Atom ζ 0 → ZFSet.{u}) (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)
  (si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop)

/-- The second side of a valid judgement is related too. -/
theorem Valid.right {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : Valid ε A D si Γ e₁ e₂ t) {δ : Fin n → Slot.{u} V} (hδ : EnvRel ε A D Γ δ) :
    rel ε A D δ t (dml ε δ e₂) (dcl A δ e₂) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h δ hδ
  rw [← h₁, ← h₂]; exact h₃

/-- The second side of a valid type equality decodes to a correspondence when the first is small
(both decode to the same relation, on the same carriers). -/
theorem Valid.corr_right {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ : Expr ζ 0 n} {l : Level 0}
    (h : Valid ε A D si Γ e₁ e₂ (.sort l)) {δ : Fin n → Slot.{u} V} (hδ : EnvRel ε A D Γ δ)
    (hs₁ : Small si e₁) :
    Corr (dml ε δ e₂) (dcl A δ e₂) (rel ε A D δ e₂) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := h δ hδ
  obtain ⟨hr, hc⟩ := h₄ (lev l) rfl
  rw [← h₁, ← h₂, ← hr]; exact hc hs₁

/-- **var**: a variable's two values are related at its type (`EnvRel`); as a code, its decoding
is its slot, a correspondence (`SlotOK`). -/
theorem valid_var {n : Nat} {Γ : Ctx ζ 0 0 n} (v : Var n) :
    Valid ε A D si Γ (.var v) (.var v) (Γ.get v) := by
  intro δ hδ
  exact ⟨rfl, rfl, (hδ v).1, fun k hk => ⟨rfl, fun _ => ((hδ v).2 k hk).restrict⟩⟩

theorem valid_symm {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (hsm' : Small si e₂ → Small si e₁)
    (h : Valid ε A D si Γ e₁ e₂ t) : Valid ε A D si Γ e₂ e₁ t := by
  intro δ hδ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h δ hδ
  refine ⟨h₁.symm, h₂.symm, h₁ ▸ h₂ ▸ h₃, fun k hk => ⟨(h₄ k hk).1.symm, fun hs => ?_⟩⟩
  rw [← h₁, ← h₂, ← (h₄ k hk).1]
  exact (h₄ k hk).2 (hsm' hs)

theorem valid_trans {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ e₃ t : Expr ζ 0 n}
    (h₁₂ : Valid ε A D si Γ e₁ e₂ t) (h₂₃ : Valid ε A D si Γ e₂ e₃ t) :
    Valid ε A D si Γ e₁ e₃ t := by
  intro δ hδ
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h₁₂ δ hδ
  obtain ⟨b₁, b₂, -, b₄⟩ := h₂₃ δ hδ
  exact ⟨a₁.trans b₁, a₂.trans b₂, a₃, fun k hk => ⟨(a₄ k hk).1.trans (b₄ k hk).1, (a₄ k hk).2⟩⟩

/-- **sort**: `Sort l : Sort (l + 1)` on both sides. -/
theorem valid_sort {n : Nat} {Γ : Ctx ζ 0 0 n} (l : Level 0) :
    Valid ε A D si Γ (.sort l) (.sort l) (.sort l.succ) := by
  intro δ _
  refine ⟨rfl, rfl, ?_, fun _ _ => ⟨rfl, False.elim⟩⟩
  show univRel (lev l.succ) (ZFSet.sort (lev l)) (univ (lev l))
  simp only [lev, Level.eval_succ]
  exact ⟨ZFSet.sort_mem_succ _, univ_mem_univ _⟩

/-- **Conversion**: a type equality is an equality of relations. -/
theorem valid_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} {l : Level 0} {e₁ e₂ t₁ t₂ : Expr ζ 0 n}
    (ht : Valid ε A D si Γ t₁ t₂ (.sort l)) (he : Valid ε A D si Γ e₁ e₂ t₁) :
    Valid ε A D si Γ e₁ e₂ t₂ := by
  intro δ hδ
  have heq := ((ht δ hδ).2.2.2 (lev l) rfl).1
  rw [← heq]
  exact he δ hδ

/-- **Proof irrelevance**, at a small proposition: a truth value has at most one member on each
side. -/
theorem valid_proofIrrel {n : Nat} {Γ : Ctx ζ 0 0 n} {p h₁ h₂ : Expr ζ 0 n}
    (hsp : Small si p) (hp : Valid ε A D si Γ p p (.sort .zero))
    (h₁v : Valid ε A D si Γ h₁ h₁ p) (h₂v : Valid ε A D si Γ h₂ h₂ p) :
    Valid ε A D si Γ h₁ h₂ p := by
  intro δ hδ
  obtain ⟨-, -, hpr, hp₄⟩ := hp δ hδ
  have hc := (hp₄ 0 rfl).2 hsp
  obtain ⟨-, -, r₁, -⟩ := h₁v δ hδ
  obtain ⟨-, -, r₂, -⟩ := h₂v δ hδ
  have m₁ := rel_mem ε A D r₁
  have m₂ := rel_mem ε A D r₂
  refine ⟨ZFSet.eq_of_mem_truth hpr.1 m₁.1 m₂.1,
    (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ hpr.2) m₁.2).trans
      (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ hpr.2) m₂.2).symm, r₁, fun k hk => ?_⟩
  exact absurd (hk ▸ hc) (not_corr_univRel k)

end CLB
